//! Today's date in the local time zone, as `Std.Time.PlainDate.now` reads it for the clause
//! `@[deprecated]`'s missing-`since` hint offers (`currentDate`, vendored
//! `src/Lean/Linter/Deprecated.lean:42-45`): the zone is `TZ`, else `/etc/localtime`, a TZif file
//! with its POSIX footer rule (`src/Std/Time/Zoned/Database/{TZdb,TzIf,PosixTz}.lean`), and UTC
//! when no zone can be read. The pin's Windows build asks ICU instead; this one has no zone
//! file there and answers in UTC.
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

const DAY: i64 = 86_400;

/// Today, `YYYY-MM-DD` (`PlainDate.toLeanDateString`).
pub(crate) fn today() -> String {
    let now = match SystemTime::now().duration_since(UNIX_EPOCH) {
        Ok(since) => i64::try_from(since.as_secs()).unwrap_or(0),
        Err(before) => -i64::try_from(before.duration().as_secs()).unwrap_or(0),
    };
    let offset = local_zone_file()
        .and_then(|path| std::fs::read(path).ok())
        .and_then(|bytes| Zone::parse(&bytes))
        .map_or(0, |zone| zone.offset_at(now));
    let (year, month, day) = civil((now + offset).div_euclid(DAY));
    format!("{year:04}-{month:02}-{day:02}")
}

/// `TZdb.resolveLocalPath`: a set `TZ` that names no file on disk is an error, not
/// `/etc/localtime`.
fn local_zone_file() -> Option<PathBuf> {
    let default = || Some(PathBuf::from("/etc/localtime"));
    let Some(zone) = std::env::var_os("TZ") else {
        return default();
    };
    let zone = zone.to_str()?;
    let relative = match zone.strip_prefix(':') {
        Some("") => return default(),
        Some(path) if path.starts_with('/') => return Some(PathBuf::from(path)),
        Some(path) => path,
        None if zone.is_empty() => return default(),
        None => zone,
    };
    let configured = std::env::var_os("TZDIR")
        .filter(|directory| !directory.is_empty() && Path::new(directory).exists())
        .map(PathBuf::from);
    configured
        .into_iter()
        .chain(
            [
                "/usr/share/zoneinfo",
                "/share/zoneinfo",
                "/etc/zoneinfo",
                "/usr/share/lib/zoneinfo",
            ]
            .map(PathBuf::from),
        )
        .map(|directory| directory.join(relative))
        .find(|path| path.exists())
}

/// The day number since 1970-01-01 of a proleptic Gregorian date.
fn day_number(year: i64, month: i64, day: i64) -> i64 {
    let year = if month <= 2 { year - 1 } else { year };
    let era = year.div_euclid(400);
    let of_era = year.rem_euclid(400);
    let of_year = (153 * ((month + 9) % 12) + 2) / 5 + day - 1;
    era * 146_097 + of_era * 365 + of_era / 4 - of_era / 100 + of_year - 719_468
}

/// The proleptic Gregorian date of a day number.
fn civil(days: i64) -> (i64, i64, i64) {
    let days = days + 719_468;
    let era = days.div_euclid(146_097);
    let of_era = days.rem_euclid(146_097);
    let year = (of_era - of_era / 1_460 + of_era / 36_524 - of_era / 146_096) / 365;
    let of_year = of_era - (365 * year + year / 4 - year / 100);
    let shifted = (5 * of_year + 2) / 153;
    let day = of_year - (153 * shifted + 2) / 5 + 1;
    let month = if shifted < 10 {
        shifted + 3
    } else {
        shifted - 9
    };
    (year + era * 400 + i64::from(month <= 2), month, day)
}

fn leap(year: i64) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

/// A zone's rules (`TimeZone.ZoneRules`): offsets east of UTC, in seconds.
struct Zone {
    initial: i64,
    /// Each transition's instant and the offset from it on.
    transitions: Vec<(i64, i64)>,
    /// The footer's rule, past the last transition.
    recurring: Option<Recurring>,
}

/// `RecurringRule`: the standard offset, and daylight time's offset, start and end.
struct Recurring {
    standard: i64,
    daylight: Option<(i64, Change, Change)>,
}

/// `TransitionRule`: a day of the year and a wall-clock time on it, in seconds.
struct Change {
    day: ChangeDay,
    time: i64,
}

enum ChangeDay {
    /// The `week`-th (5: the last) `weekday` (0: Sunday) of `month`.
    Weekday { month: i64, week: i64, weekday: i64 },
    /// 1 to 365, never counting 29 February.
    Julian(i64),
    /// 0 to 365, counting it.
    ZeroBased(i64),
}

impl Zone {
    /// `parseTZif` and `convertTZif`: the 64-bit block and its footer when the file has them.
    fn parse(bytes: &[u8]) -> Option<Self> {
        let mut reader = Reader(bytes);
        let first = reader.block(4)?;
        let Some((version, mut zone)) = reader.block(8) else {
            return Some(first.1);
        };
        if reader.byte() == Some(b'\n') {
            let end = reader.0.iter().position(|byte| *byte == b'\n');
            let footer = &reader.0[..end.unwrap_or(reader.0.len())];
            if !footer.is_empty() {
                // Version 3 allows a change's hour from -167 to 167.
                zone.recurring = Some(Recurring::parse(footer, version == b'3')?);
            }
        }
        Some(zone)
    }

    /// `ZoneRules.findLocalTimeTypeForTimestamp`.
    fn offset_at(&self, now: i64) -> i64 {
        let Some(last) = self.transitions.iter().rposition(|(at, _)| *at <= now) else {
            return self.initial;
        };
        match &self.recurring {
            Some(rule) if last + 1 == self.transitions.len() => rule.offset_at(now),
            _ => self.transitions[last].1,
        }
    }
}

impl Recurring {
    /// `parsePosixTz`: `EST5EDT,M3.2.0,M11.1.0`, whose offsets count west.
    fn parse(footer: &[u8], extended: bool) -> Option<Self> {
        let mut reader = Reader(footer);
        reader.zone_name()?;
        let standard = -reader.signed_time(24)?;
        if reader.0.is_empty() || reader.zone_name().is_none() {
            return Some(Self {
                standard,
                daylight: None,
            });
        }
        let daylight = match reader.0.first() {
            Some(b'0'..=b'9' | b'+' | b'-') => -reader.signed_time(24)?,
            _ => standard + 3_600,
        };
        if reader.byte() != Some(b',') {
            return Some(Self {
                standard,
                daylight: None,
            });
        }
        let start = reader.change(extended)?;
        reader.expect(b',')?;
        let end = reader.change(extended)?;
        Some(Self {
            standard,
            daylight: Some((daylight, start, end)),
        })
    }

    /// `RecurringRule.timezoneAt`: daylight time starts on the standard clock and ends on its
    /// own, and spans the new year in the southern hemisphere.
    fn offset_at(&self, now: i64) -> i64 {
        let Some((daylight, start, end)) = &self.daylight else {
            return self.standard;
        };
        let (year, _, _) = civil(now.div_euclid(DAY));
        let start = start.day.number(year) * DAY + start.time - self.standard;
        let end = end.day.number(year) * DAY + end.time - daylight;
        let summer = if start <= end {
            start <= now && now < end
        } else {
            now < end || start <= now
        };
        if summer { *daylight } else { self.standard }
    }
}

impl ChangeDay {
    fn number(&self, year: i64) -> i64 {
        match *self {
            Self::Weekday {
                month,
                week,
                weekday,
            } => {
                // 1970-01-01 was a Thursday.
                let weekday_of = |day: i64| (day + 4).rem_euclid(7);
                if week == 5 {
                    let next = if month == 12 {
                        day_number(year + 1, 1, 1)
                    } else {
                        day_number(year, month + 1, 1)
                    };
                    let last = next - 1;
                    last - (weekday_of(last) - weekday).rem_euclid(7)
                } else {
                    let first = day_number(year, month, 1);
                    first + (weekday - weekday_of(first)).rem_euclid(7) + 7 * (week - 1)
                }
            }
            Self::Julian(day) => {
                day_number(year, 1, 1) + day - 1 + i64::from(leap(year) && day >= 60)
            }
            Self::ZeroBased(day) => day_number(year, 1, 1) + day,
        }
    }
}

/// The unread rest of a zone file or footer.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, count: usize) -> Option<&'a [u8]> {
        let (taken, rest) = self.0.split_at_checked(count)?;
        self.0 = rest;
        Some(taken)
    }

    fn byte(&mut self) -> Option<u8> {
        self.take(1).map(|bytes| bytes[0])
    }

    fn expect(&mut self, byte: u8) -> Option<()> {
        (self.byte()? == byte).then_some(())
    }

    /// A big-endian signed integer of `width` bytes.
    fn integer(&mut self, width: usize) -> Option<i64> {
        let bytes = self.take(width)?;
        let sign = if bytes.first()? & 0x80 == 0 { 0 } else { -1 };
        Some(
            bytes
                .iter()
                .fold(sign, |value, byte| (value << 8) | i64::from(*byte)),
        )
    }

    /// One TZif block (RFC 8536) whose instants take `width` bytes: its version byte and rules.
    fn block(&mut self, width: usize) -> Option<(u8, Zone)> {
        if self.take(4)? != b"TZif" {
            return None;
        }
        let version = self.byte()?;
        self.take(15)?;
        let mut count = || usize::try_from(self.integer(4)?).ok();
        let (ut_indicators, wall_indicators, leaps) = (count()?, count()?, count()?);
        let (instants, types, characters) = (count()?, count()?, count()?);
        let times = self.take(instants.checked_mul(width)?)?;
        let indices = self.take(instants)?;
        let mut kinds = Reader(self.take(types.checked_mul(6)?)?);
        self.take(characters)?;
        self.take(leaps.checked_mul(width + 4)?)?;
        self.take(wall_indicators)?;
        self.take(ut_indicators)?;
        let mut offsets = Vec::new();
        while !kinds.0.is_empty() {
            offsets.push(kinds.integer(4)?);
            kinds.take(2)?;
        }
        let mut transitions = Vec::new();
        for (time, index) in times.chunks_exact(width).zip(indices) {
            let offset = offsets.get(usize::from(*index))?;
            transitions.push((Reader(time).integer(width)?, *offset));
        }
        let initial = *offsets.first()?;
        Some((
            version,
            Zone {
                initial,
                transitions,
                recurring: None,
            },
        ))
    }

    /// A POSIX zone name, letters or `<…>`; `None` when there is none.
    fn zone_name(&mut self) -> Option<()> {
        let quoted = self.0.first() == Some(&b'<');
        if quoted {
            self.byte();
        }
        let length = self
            .0
            .iter()
            .take_while(|byte| {
                byte.is_ascii_alphabetic()
                    || quoted && (byte.is_ascii_digit() || matches!(byte, b'+' | b'-'))
            })
            .count();
        self.take(length)?;
        if quoted {
            self.expect(b'>')?;
        }
        (length > 0).then_some(())
    }

    fn number(&mut self, most: i64) -> Option<i64> {
        let length = self
            .0
            .iter()
            .take_while(|byte| byte.is_ascii_digit())
            .count();
        let digits = std::str::from_utf8(self.take(length)?).ok()?;
        digits.parse().ok().filter(|value| *value <= most)
    }

    /// `[+|-]hh[:mm[:ss]]`, in seconds.
    fn signed_time(&mut self, most_hours: i64) -> Option<i64> {
        let negative = self.0.first() == Some(&b'-');
        if matches!(self.0.first(), Some(b'+' | b'-')) {
            self.byte();
        }
        let mut seconds = self.number(most_hours)? * 3_600;
        for unit in [60, 1] {
            if self.0.first() != Some(&b':') {
                break;
            }
            self.byte();
            seconds += self.number(59)? * unit;
        }
        Some(if negative { -seconds } else { seconds })
    }

    /// `Mm.w.d`, `Jn` or `n`, then `/time`, two o'clock without it.
    fn change(&mut self, extended: bool) -> Option<Change> {
        let day = match self.0.first()? {
            b'M' => {
                self.byte();
                let month = self.number(12).filter(|month| *month > 0)?;
                self.expect(b'.')?;
                let week = self.number(5).filter(|week| *week > 0)?;
                self.expect(b'.')?;
                let weekday = self.number(6)?;
                ChangeDay::Weekday {
                    month,
                    week,
                    weekday,
                }
            }
            b'J' => {
                self.byte();
                ChangeDay::Julian(self.number(365).filter(|day| *day > 0)?)
            }
            _ => ChangeDay::ZeroBased(self.number(365)?),
        };
        let time = if self.0.first() == Some(&b'/') {
            self.byte();
            self.signed_time(if extended { 167 } else { 24 })?
        } else {
            7_200
        };
        Some(Change { day, time })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn day_numbers_and_dates_are_inverse() {
        for (date, day) in [
            ((1970, 1, 1), 0),
            ((1969, 12, 31), -1),
            ((2000, 2, 29), 11_016),
            ((2000, 3, 1), 11_017),
            ((2026, 12, 21), 20_808),
            ((1600, 1, 1), -135_140),
        ] {
            assert_eq!(day_number(date.0, date.1, date.2), day, "{date:?}");
            assert_eq!(civil(day), date, "{day}");
        }
        for day in (-800_000..800_000).step_by(37) {
            let (year, month, date) = civil(day);
            assert_eq!(day_number(year, month, date), day);
        }
    }

    /// The offsets RFC 8536's footer rules give at their edges. Every instant is Unix time.
    #[test]
    fn footer_rules_change_at_their_edges() {
        let offset = |footer: &str, extended, now| {
            Recurring::parse(footer.as_bytes(), extended)
                .unwrap_or_else(|| panic!("{footer}"))
                .offset_at(now)
        };
        // New York: 2026-03-08 07:00Z and 2026-11-01 06:00Z.
        let new_york = "EST5EDT,M3.2.0,M11.1.0";
        for (now, hours) in [
            (1_772_953_199, -5),
            (1_772_953_200, -4),
            (1_793_512_799, -4),
            (1_793_512_800, -5),
        ] {
            assert_eq!(offset(new_york, false, now), hours * 3_600, "{now}");
        }
        // London's last Sundays: 2026-03-29 01:00Z and 2026-10-25 01:00Z.
        let london = "GMT0BST,M3.5.0/1,M10.5.0";
        for (now, hours) in [
            (1_774_745_999, 0),
            (1_774_746_000, 1),
            (1_792_889_999, 1),
            (1_792_890_000, 0),
        ] {
            assert_eq!(offset(london, false, now), hours * 3_600, "{now}");
        }
        // Sydney's daylight time spans the new year.
        let sydney = "AEST-10AEDT,M10.1.0,M4.1.0/3";
        assert_eq!(offset(sydney, false, 1_767_225_600), 11 * 3_600);
        assert_eq!(offset(sydney, false, 1_782_864_000), 10 * 3_600);
        // A quoted name, a part-hour offset, and no daylight time.
        assert_eq!(offset("<+0545>-5:45", false, 0), 20_700);
        // Greenland's version-3 rule changes before midnight.
        let nuuk = "<-02>2<-01>,M3.5.0/-1,M10.5.0/0";
        assert_eq!(offset(nuuk, true, 1_782_864_000), -3_600);
        assert!(Recurring::parse(b"", false).is_none());
        assert!(Recurring::parse(b"EST5EDT,M13.2.0,M11.1.0", false).is_none());
    }

    #[test]
    fn a_zone_file_answers_from_its_transitions_then_its_footer() {
        // One 64-bit block after an empty 32-bit one: UTC until 1,000,000, then +1 h until
        // 2,000,000, then the footer.
        let mut file = Vec::new();
        for (width, times) in [(4, &[][..]), (8, &[1_000_000_i64, 2_000_000][..])] {
            file.extend_from_slice(b"TZif2");
            file.extend_from_slice(&[0; 15]);
            for count in [0, 0, 0, times.len() as u32, 2, 4] {
                file.extend_from_slice(&count.to_be_bytes());
            }
            for time in times {
                file.extend_from_slice(&time.to_be_bytes()[8 - width..]);
            }
            file.extend_from_slice(&[1, 0][..times.len()]);
            for offset in [0_i32, 3_600] {
                file.extend_from_slice(&offset.to_be_bytes());
                file.extend_from_slice(&[0, 0]);
            }
            file.extend_from_slice(b"UTC\0");
        }
        file.extend_from_slice(b"\nXXX-3\n");
        let zone = Zone::parse(&file).expect("a zone file");
        for (now, hours) in [(999_999, 0), (1_000_000, 1), (1_999_999, 1), (2_000_000, 3)] {
            assert_eq!(zone.offset_at(now), hours * 3_600, "{now}");
        }
        for end in 0..file.len() {
            // A truncated file is refused or read without its footer, never a panic.
            let _ = Zone::parse(&file[..end]);
        }
        assert!(Zone::parse(b"not a zone").is_none());
    }
}
