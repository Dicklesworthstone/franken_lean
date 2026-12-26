#!/usr/bin/env -S python3 -I -S
"""Extract native source-import extension layouts from pinned Lean source data.

No Lean code executes. Field order, pointer/scalar slots, scoped-entry tags and
attribute-kind tags come from the declarations, not observations of one fixture.
Only the supported field types have a physical layout; drift fails closed.
"""
import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VENDOR = ROOT / "vendor/lean4-src"
OUTPUT = ROOT / "crates/fln-olean/src/source_extension_format.rs"


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated Lean comment")
    return "".join(out)


def declaration(text, kind, name):
    found = re.search(r"^" + kind + r" " + re.escape(name) + r"[^\n]*\n", text, re.M)
    if found is None:
        raise ValueError(f"missing {kind} {name}")
    end = re.search(r"^\S", text[found.end():], re.M)
    return text[found.end():found.end() + end.start()] if end else text[found.end():]


def constructor_fields(body, result=None):
    """Read the closed, first-order constructor declarations used below."""
    constructors = []
    for name, signature in re.findall(r"^[ \t]*\|[ \t]*(\w+)[ \t]*([^\n]*)$", body, re.M):
        fields = []
        for group in re.findall(r"\(([^()]*)\)", signature):
            names, ty = group.split(":", 1)
            ty = ty.split(":=", 1)[0].strip()
            fields.extend((field, ty) for field in names.split())
        suffix = re.sub(r"\([^()]*\)", "", signature).strip()
        if suffix and suffix != f": {result}":
            raise ValueError(f"unsupported constructor {name} suffix: {suffix}")
        constructors.append((name, fields))
    return constructors


def parser_contract(text):
    """Extract parser-journal layout and literal descriptor vocabulary."""
    extension = text["src/Lean/Parser/Extension.lean"]
    basic = text["src/Lean/Parser/Basic.lean"]
    prelude = text["src/Init/Prelude.lean"]
    namespace = re.search(r"^namespace (Lean)\s*\nnamespace (Parser)\s*$", extension, re.M)
    registration = re.search(
        r"builtin_initialize (\w+) : ParserExtension ←\s*registerScopedEnvExtension\s*\{"
        r"\s*mkInitial\s*:= ParserExtension\.mkInitial"
        r"\s*addEntry\s*:= ParserExtension\.addEntryImpl"
        r"\s*toOLeanEntry\s*:= ParserExtension\.Entry\.toOLeanEntry"
        r"\s*ofOLeanEntry\s*:= ParserExtension\.OLeanEntry\.toEntry\s*\}", extension)
    if namespace is None or registration is None:
        raise ValueError("parser extension registration drift")
    if not re.search(r"abbrev ParserExtension := ScopedEnvExtension OLeanEntry Entry State", extension):
        raise ValueError("parser extension scope wrapper drift")
    if not re.search(r"^abbrev Token := String\s*$", text["src/Lean/Parser/Types.lean"], re.M):
        raise ValueError("parser token representation drift")
    kind_alias = re.search(r"^abbrev (SyntaxNodeKind) := (Name)\s*$", prelude, re.M)
    if kind_alias is None:
        raise ValueError("syntax kind representation drift")
    lines = ["", f'pub const PARSER_EXTENSION: &str = "{namespace[1]}.{namespace[2]}.{registration[1]}";']
    constructors = constructor_fields(declaration(extension, "inductive", "OLeanEntry"), "OLeanEntry")
    expected = {
        "token": [("val", "Token")],
        "kind": [("val", "SyntaxNodeKind")],
        "category": [("catName", "Name"), ("declName", "Name"), ("behavior", "LeadingIdentBehavior")],
        "parser": [("catName", "Name"), ("declName", "Name"), ("prio", "Nat")],
    }
    if dict(constructors) != expected or len(constructors) != len(expected):
        raise ValueError(f"parser extension constructor drift: {constructors}")
    for tag, (name, fields) in enumerate(constructors):
        prefix = f"PARSER_{name.upper()}"
        lines.append(f"pub const PARSER_ENTRY_{name.upper()}: u8 = {tag};")
        pointers, scalars = 0, 0
        for field, ty in fields:
            field = re.sub(r"([a-z])([A-Z])", r"\1_\2", field).upper()
            if ty == "LeadingIdentBehavior":
                lines.append(f"pub const {prefix}_{field}_SCALAR: usize = {scalars};")
                scalars += 1
            else:
                lines.append(f"pub const {prefix}_{field}: usize = {pointers};")
                pointers += 1
        lines += [f"pub const {prefix}_POINTERS: usize = {pointers};",
                  f"pub const {prefix}_SCALAR_BYTES: usize = {scalars};"]
    behaviors = constructor_fields(declaration(basic, "inductive", "LeadingIdentBehavior"))
    if behaviors != [("default", []), ("symbol", []), ("both", [])]:
        raise ValueError(f"leading identifier behavior drift: {behaviors}")
    for tag, (name, _) in enumerate(behaviors):
        lines.append(f"pub const PARSER_IDENT_{name.upper()}: u8 = {tag};")
    scope = declaration(text["src/Lean/ScopedEnvExtension.lean"], "inductive", "Entry")
    signatures = re.findall(r"^\s*\|\s*(\w+)\s*:\s*([^\n]*)$", scope, re.M)
    if signatures != [("global", "α → Entry α"), ("scoped", "Name → α → Entry α")]:
        raise ValueError(f"parser scope payload drift: {signatures}")
    for name, signature in signatures:
        fields = signature.split(" → ")[:-1]
        prefix = f"PARSER_SCOPE_{name.upper()}"
        lines.append(f"pub const {prefix}_POINTERS: usize = {len(fields)};")
        for index, ty in enumerate(fields):
            field = "NAMESPACE" if ty == "Name" else "ENTRY"
            lines.append(f"pub const {prefix}_{field}: usize = {index};")

    # These are Expr constructor applications, so their arities count every
    # declared argument, rather than physical pointer/scalar slots.
    descriptors = constructor_fields(declaration(prelude, "inductive", "ParserDescr"))
    expected_types = {
        "const": ["Name"], "unary": ["Name", "ParserDescr"],
        "binary": ["Name", "ParserDescr", "ParserDescr"],
        "node": ["SyntaxNodeKind", "Nat", "ParserDescr"],
        "trailingNode": ["SyntaxNodeKind", "Nat", "Nat", "ParserDescr"],
        "symbol": ["String"], "nonReservedSymbol": ["String", "Bool"],
        "cat": ["Name", "Nat"], "parser": ["Name"],
        "nodeWithAntiquot": ["String", "SyntaxNodeKind", "ParserDescr"],
        "sepBy": ["ParserDescr", "String", "ParserDescr", "Bool"],
        "sepBy1": ["ParserDescr", "String", "ParserDescr", "Bool"],
        "unicodeSymbol": ["String", "String", "Bool"],
    }
    actual_types = {name: [ty for _, ty in fields] for name, fields in descriptors}
    if actual_types != expected_types or len(descriptors) != len(expected_types):
        raise ValueError(f"ParserDescr constructor drift: {descriptors}")
    lines.append("pub const PARSER_DESCR_CONSTRUCTORS: &[(&str, usize)] = &[")
    for name, fields in descriptors:
        lines.append(f'    ("Lean.ParserDescr.{name}", {len(fields)}),')
    lines.append("];")
    qualified = {"Name": "Lean.Name", "SyntaxNodeKind": "Lean.SyntaxNodeKind", "ParserDescr": "Lean.ParserDescr"}
    lines += ["#[rustfmt::skip]", "pub const PARSER_DESCR_CONSTRUCTOR_FIELDS: &[(&str, &[&str])] = &["]
    for name, fields in descriptors:
        types = ", ".join(f'"{qualified.get(ty, ty)}"' for _, ty in fields)
        lines.append(f'    ("Lean.ParserDescr.{name}", &[{types}]),')
    lines.append("];")
    declared = re.findall(r"Expr\.const `([\w.]+) _ =>", declaration(extension, "unsafe def", "mkParserOfConstantUnsafe"))
    type_constants = {
        "Lean.Parser.Parser": "PARSER_TYPE",
        "Lean.Parser.TrailingParser": "TRAILING_PARSER_TYPE",
        "Lean.ParserDescr": "PARSER_DESCR_TYPE",
        "Lean.TrailingParserDescr": "TRAILING_PARSER_DESCR_TYPE",
    }
    if set(declared) != set(type_constants) or len(declared) != len(type_constants):
        raise ValueError(f"parser declared type classification drift: {declared}")
    trailing_alias = re.search(r"^abbrev (TrailingParserDescr) := (ParserDescr)\s*$", prelude, re.M)
    if trailing_alias is None:
        raise ValueError("trailing descriptor abbreviation drift")
    for name in declared:
        lines.append(f'pub const {type_constants[name]}: &str = "{name}";')
    lines.append("pub const PARSER_TYPE_ALIASES: &[(&str, &str)] = &[")
    for alias in [kind_alias, trailing_alias]:
        lines.append(f'    ("Lean.{alias[1]}", "Lean.{alias[2]}"),')
    lines.append("];")

    # Validate the literal Name helpers before making their spelling/arity
    # available to an owner-checked Expr consumer. These are vocabulary, never
    # permission to execute a same-named ambient declaration.
    names = constructor_fields(declaration(prelude, "inductive", "Name"), "Name")
    if names != [("anonymous", []), ("str", [("pre", "Name"), ("str", "String")]),
                 ("num", [("pre", "Name"), ("i", "Nat")])]:
        raise ValueError(f"Name literal constructor drift: {names}")
    lines.append("pub const PARSER_NAME_CONSTRUCTOR_FIELDS: &[(&str, &[&str])] = &[")
    for name, fields in names:
        types = ", ".join(f'"{qualified.get(ty, ty)}"' for _, ty in fields)
        lines.append(f'    ("Lean.Name.{name}", &[{types}]),')
    lines.append("];")
    booleans = constructor_fields(declaration(prelude, "inductive", "Bool"), "Bool")
    if booleans != [("false", []), ("true", [])]:
        raise ValueError(f"Bool literal constructor drift: {booleans}")
    lines += ["#[rustfmt::skip]", "pub const PARSER_BOOL_CONSTRUCTOR_FIELDS: &[(&str, &[&str])] = &["]
    for name, _ in booleans:
        lines.append(f'    ("Bool.{name}", &[]),')
    lines.append("];")
    naturals = constructor_fields(declaration(prelude, "inductive", "Nat"), "Nat")
    if naturals != [("zero", []), ("succ", [("n", "Nat")])]:
        raise ValueError(f"Nat literal constructor drift: {naturals}")
    lines += ["#[rustfmt::skip]", "pub const PARSER_NAT_CONSTRUCTOR_FIELDS: &[(&str, &[&str])] = &["]
    for name, fields in naturals:
        types = ", ".join(f'"{ty}"' for _, ty in fields)
        lines.append(f'    ("Nat.{name}", &[{types}]),')
    lines.append("];")
    helpers = [(name, len(fields)) for name, fields in names]
    for name, parameters, value in [
        ("mkStr", "(p : Name) (s : String)", "Name.str p s"),
        ("mkNum", "(p : Name) (v : Nat)", "Name.num p v"),
        ("mkSimple", "(s : String)", ".str .anonymous s"),
    ]:
        pattern = rf"^abbrev {name} {re.escape(parameters)} : Name :=\s*\n\s*{re.escape(value)}\s*$"
        if not re.search(pattern, prelude, re.M):
            raise ValueError(f"Name literal helper drift: {name}")
        helpers.append((name, len(re.findall(r"\(", parameters))))
    for count in range(1, 9):
        name = f"mkStr{count}"
        match = re.search(rf"^@\[expose, reducible\] def {name} \(([^:]+) : String\) : Name :=\s*\n\s*([^\n]+)", prelude, re.M)
        if match is None:
            raise ValueError(f"Name literal helper missing: {name}")
        parameters = match[1].split()
        if len(parameters) != count:
            raise ValueError(f"Name literal helper arity drift: {name}")
        value = ".anonymous"
        for parameter in parameters:
            value = f".str {value if value == '.anonymous' else '(' + value + ')'} {parameter}"
        if match[2].strip() != value:
            raise ValueError(f"Name literal helper body drift: {name}")
        helpers.append((name, len(parameters)))
    lines.append("pub const PARSER_NAME_LITERAL_FORMS: &[(&str, usize)] = &[")
    for name, arity in helpers:
        lines.append(f'    ("Lean.Name.{name}", {arity}),')
    lines.append("];")
    instance = re.search(r"^instance (instOfNatNat) \(n : Nat\) : OfNat Nat n where\s*\n\s*ofNat := n\s*$", prelude, re.M)
    if instance is None or not re.search(r"^class OfNat \(α : Type u\) \(_ : Nat\) where\s*\n\s*ofNat : α\s*$", prelude, re.M):
        raise ValueError("canonical Nat numeral instance drift")
    lines.append(f'pub const PARSER_NAT_LITERAL_INSTANCE: &str = "{instance[1]}";')
    lines.append('pub const PARSER_NAT_LITERAL_PROJECTION: &str = "OfNat.ofNat";')
    return lines



def parser_attribute_contract(text):
    """Extract the data-only parser attribute builder and its persistent row."""
    attributes = text["src/Lean/Attributes.lean"]
    namespace = re.search(r"^namespace (Lean)\s*$", attributes, re.M)
    if namespace is None or not re.search(
        r"^structure AttributeExtensionOLeanEntry where\s*$", attributes, re.M
    ):
        raise ValueError("attribute builder entry declaration drift")
    fields = re.findall(
        r"^\s+(\w+)\s*:\s*([^\n]+)",
        declaration(attributes, "structure", "AttributeExtensionOLeanEntry"), re.M)
    fields = [(name, ty.strip()) for name, ty in fields]
    if fields != [("builderId", "Name"), ("ref", "Name"), ("args", "List DataValue")]:
        raise ValueError(f"attribute builder entry layout drift: {fields}")
    schema = ("abbrev AttributeExtension := PersistentEnvExtension AttributeExtensionOLeanEntry "
              "(AttributeExtensionOLeanEntry × AttributeImpl) AttributeExtensionState")
    if schema not in attributes:
        raise ValueError("attribute builder extension schema drift")
    registration = re.search(
        r"builtin_initialize (\w+) : AttributeExtension ←\s*registerPersistentEnvExtension\s*\{"
        r"\s*mkInitial\s*:= AttributeExtension\.mkInitial"
        r"\s*addImportedFn\s*:= AttributeExtension\.addImported"
        r"\s*addEntryFn\s*:= addAttrEntry"
        r"\s*exportEntriesFn\s*:= fun s => s\.newEntries\.reverse\.toArray"
        r'\s*statsFn\s*:= fun s => format "number of local entries: " \+\+ format s\.newEntries\.length'
        r"\s*\}", attributes)
    if registration is None:
        raise ValueError("attribute builder registration or export ordering drift")
    lines = ["", f'pub const ATTRIBUTE_EXTENSION: &str = "{namespace[1]}.{registration[1]}";',
             "pub const ATTRIBUTE_ENTRY_TAG: u8 = 0;"]
    for index, (field, _) in enumerate(fields):
        field = re.sub(r"([a-z])([A-Z])", r"\1_\2", field).upper()
        lines.append(f"pub const ATTRIBUTE_ENTRY_{field}: usize = {index};")
    lines += [f"pub const ATTRIBUTE_ENTRY_POINTERS: usize = {len(fields)};",
              "pub const ATTRIBUTE_ENTRY_SCALAR_BYTES: usize = 0;"]

    values = constructor_fields(declaration(text["src/Lean/Data/KVMap.lean"], "inductive", "DataValue"))
    expected = {
        "ofString": [("v", "String")], "ofBool": [("v", "Bool")],
        "ofName": [("v", "Name")], "ofNat": [("v", "Nat")],
        "ofInt": [("v", "Int")], "ofSyntax": [("v", "Syntax")],
    }
    if dict(values) != expected or len(values) != len(expected):
        raise ValueError(f"DataValue constructor drift: {values}")
    for tag, (name, fields) in enumerate(values):
        if name == "ofName":
            lines += [f"pub const DATA_VALUE_NAME_TAG: u8 = {tag};",
                      "pub const DATA_VALUE_NAME_VALUE: usize = 0;",
                      f"pub const DATA_VALUE_NAME_POINTERS: usize = {len(fields)};",
                      "pub const DATA_VALUE_NAME_SCALAR_BYTES: usize = 0;"]

    parsers = text["src/Lean/Parser/Extension.lean"]
    builder = re.search(
        r"registerAttributeImplBuilder `(\w+) fun ref args =>\s*match args with"
        r"\s*\| \[DataValue\.ofName attrName, DataValue\.ofName catName\]"
        r" => pure \$ mkParserAttributeImpl attrName catName ref"
        r'\s*\| _ => throw "invalid parser attribute implementation builder arguments"', parsers)
    if builder is None or not re.search(
        r"registerAttributeOfBuilder env `" + re.escape(builder[1])
        + r" ref \[DataValue\.ofName attrName, DataValue\.ofName catName\]",
        declaration(parsers, "def", "registerParserCategory")
    ):
        raise ValueError("parser attribute builder registration or argument drift")
    lines.append(f'pub const PARSER_ATTRIBUTE_BUILDER: &str = "{builder[1]}";')
    return lines


def grind_contract(text, sources):
    """Extract global user-pattern rows and verify their pinned C layout."""
    extension = text["src/Lean/Meta/Tactic/Grind/Extension.lean"]
    attr = text["src/Lean/Meta/Tactic/Grind/Attr.lean"]
    theorems = text["src/Lean/Meta/Tactic/Grind/Theorems.lean"]
    heads = text["src/Lean/HeadIndex.lean"]
    patterns = text["src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean"]
    namespace = re.search(r"^namespace (Lean\.Meta\.Grind)\s*$", attr, re.M)
    registration = re.search(
        r"^builtin_initialize (\w+) : Extension ← registerAttr " + chr(96) + r"grind\s*$",
        attr, re.M)
    if namespace is None or registration is None:
        raise ValueError("grind extension identity drift")
    for fragment in [
        "abbrev Extension := SimpleScopedEnvExtension Entry ExtensionState",
        "name     := name", "addEntry := ExtensionState.addEntry",
    ]:
        if fragment not in extension:
            raise ValueError("grind extension registration drift: " + fragment)
    register = declaration(attr, "def", "registerAttr")
    if "let ext ← mkExtension ref" not in register or not re.search(
        r"^def registerAttr \(attrName : Name\) \(ref : Name := by exact decl_name%\)", attr, re.M
    ):
        raise ValueError("grind extension registration reference drift")
    lines = ["", f'pub const GRIND_EXTENSION: &str = "{namespace[1]}.{registration[1]}";']
    pointer_types = {
        "Name", "Expr", "Nat", "Array Name", "List Expr", "List HeadIndex",
        "Origin", "EMatchTheoremKind", "List EMatchTheoremConstraint",
        "EMatchTheorem", "InjectiveTheorem", "FVarId", "MVarId", "Syntax", "Literal",
    }

    def constant(name):
        return re.sub(r"([a-z])([A-Z])", r"\1_\2", name).upper()

    def layout(prefix, fields):
        pointers, scalars = {}, {}
        for field, ty in fields:
            if ty == "Bool":
                scalars[field] = len(scalars)
                lines.append(f"pub const {prefix}_{constant(field)}_SCALAR: usize = {scalars[field]};")
            elif ty in pointer_types:
                pointers[field] = len(pointers)
                lines.append(f"pub const {prefix}_{constant(field)}: usize = {pointers[field]};")
            else:
                raise ValueError(f"unsupported {prefix} field type {ty!r}")
        lines.extend([
            f"pub const {prefix}_POINTERS: usize = {len(pointers)};",
            f"pub const {prefix}_SCALAR_BYTES: usize = {len(scalars)};",
        ])
        return pointers, scalars

    fields = re.findall(
        r"^\s+(\w+)\s*:\s*(.+?)(?:\s*:=.*)?$",
        declaration(extension, "structure", "EMatchTheorem"), re.M)
    fields = [(name, ty.strip()) for name, ty in fields]
    if fields != [
        ("levelParams", "Array Name"), ("proof", "Expr"), ("numParams", "Nat"),
        ("patterns", "List Expr"), ("symbols", "List HeadIndex"), ("origin", "Origin"),
        ("kind", "EMatchTheoremKind"), ("minIndexable", "Bool"),
        ("cnstrs", "List EMatchTheoremConstraint"),
    ]:
        raise ValueError(f"grind theorem field drift: {fields}")
    theorem_pointers, theorem_scalars = layout("GRIND_THM", fields)
    enums = [
        ("GRIND_ENTRY", extension, "Entry", [
            ("ext", [("declName", "Name")]), ("funCC", [("declName", "Name")]),
            ("cases", [("declName", "Name"), ("eager", "Bool")]),
            ("ematch", [("thm", "EMatchTheorem")]), ("inj", [("thm", "InjectiveTheorem")]),
        ]),
        ("GRIND_KIND", extension, "EMatchTheoremKind", [
            ("eqLhs", [("gen", "Bool")]), ("eqRhs", [("gen", "Bool")]),
            ("eqBoth", [("gen", "Bool")]), ("eqBwd", []), ("fwd", []),
            ("bwd", [("gen", "Bool")]), ("leftRight", []), ("rightLeft", []),
            ("default", [("gen", "Bool")]), ("user", []),
        ]),
        ("GRIND_ORIGIN", theorems, "Origin", [
            ("decl", [("declName", "Name")]), ("fvar", [("fvarId", "FVarId")]),
            ("stx", [("id", "Name"), ("ref", "Syntax")]), ("local", [("id", "Name")]),
        ]),
        ("GRIND_HEAD", heads, "HeadIndex", [
            ("fvar", [("fvarId", "FVarId")]), ("mvar", [("mvarId", "MVarId")]),
            ("const", [("constName", "Name")]), ("proj", [("structName", "Name"), ("idx", "Nat")]),
            ("lit", [("litVal", "Literal")]), ("sort", []), ("lam", []), ("forallE", []),
        ]),
    ]
    tags = {}
    for prefix, source, name, expected in enums:
        actual = constructor_fields(declaration(source, "inductive", name))
        if actual != expected:
            raise ValueError(f"{name} grind constructor drift: {actual}")
        for index, (name, fields) in enumerate(actual):
            key = f"{prefix}_{constant(name)}"
            tags[key] = index
            lines.append(f"pub const {key}: u8 = {index};")
            layout(key, fields)
    dont_care = re.search(r'^private def dontCare := mkConst \(Name\.mkSimple "([^"]+)"\)\s*$', patterns, re.M)
    ground = re.search(
        r"^def mkGroundPattern \(e : Expr\) : Expr :=\s*\n\s*mkAnnotation "
        + chr(96) + r"([\w.]+) e\s*$", patterns, re.M)
    if dont_care is None or ground is None:
        raise ValueError("grind normalized-pattern gadget drift")
    lines.extend([
        f'pub const GRIND_DONT_CARE: &str = "{dont_care[1]}";',
        f'pub const GRIND_GROUND_PATTERN_ANNOTATION: &str = "{ground[1]}";',
    ])

    def c_function(path, name):
        source = sources[path]
        found = re.search(r"^LEAN_EXPORT [^\n]*\b" + re.escape(name) + r"\([^;\n]*\)\{", source, re.M)
        if found is None:
            raise ValueError(f"missing pinned C function: {name}")
        end, depth = found.end(), 1
        while end < len(source) and depth:
            depth += (source[end] == "{") - (source[end] == "}")
            end += 1
        if depth:
            raise ValueError(f"unclosed pinned C function: {name}")
        return source[found.start():end]

    c_root = "stage0/stdlib/Lean/Meta/Tactic/Grind/"
    update = c_function(c_root + "Extension.c", "l_Lean_Meta_Grind_instTheoremLikeEMatchTheorem___lam__1")
    pointer_count, scalar_count = len(theorem_pointers), len(theorem_scalars)
    if f"lean_alloc_ctor(0, {pointer_count}, {scalar_count})" not in update:
        raise ValueError("compiled grind theorem allocation layout drift")
    for field, index in theorem_pointers.items():
        if not re.search(rf"lean_ctor_set\(\w+, {index}, v_{field}_\d+_\);", update):
            raise ValueError(f"compiled grind theorem pointer drift: {field}")
    for field, index in theorem_scalars.items():
        offset = rf"sizeof\(void\*\)\*{pointer_count}" + (rf" \+ {index}" if index else "")
        if not re.search(rf"lean_ctor_set_uint8\(\w+, {offset}, v_{field}_\d+_\);", update):
            raise ValueError(f"compiled grind theorem scalar drift: {field}")
    add = c_function(c_root + "EMatchTheorem.c", "l_Lean_Meta_Grind_Extension_addEMatchTheorem")
    if f"lean_alloc_ctor({tags['GRIND_ENTRY_EMATCH']}, 1, 0)" not in add:
        raise ValueError("compiled grind ematch wrapper drift")
    make = c_function(c_root + "EMatchTheorem.c", "l_Lean_Meta_Grind_mkEMatchTheorem")
    if not re.search(
        rf"(\w+) = lean_alloc_ctor\({tags['GRIND_ORIGIN_DECL']}, 1, 0\);\s*"
        rf"lean_ctor_set\(\1, 0, v_declName_\d+_\);", make
    ):
        raise ValueError("compiled grind declaration origin drift")
    attr_c = c_function(c_root + "Attr.c", "l_Lean_Meta_Grind_getAttrKindCore")
    if f"lean_box({tags['GRIND_KIND_USER']})" not in attr_c:
        raise ValueError("compiled grind user-kind scalar drift")
    head_c = c_function(
        "stage0/stdlib/Lean/HeadIndex.c",
        "l___private_Lean_HeadIndex_0__Lean_Expr_toHeadIndexQuick_x3f",
    )
    if not re.search(
        rf"(\w+) = lean_alloc_ctor\({tags['GRIND_HEAD_CONST']}, 1, 0\);\s*"
        rf"lean_ctor_set\(\1, 0, v_declName_\d+_\);", head_c
    ):
        raise ValueError("compiled constant HeadIndex layout drift")
    return lines


def original_const_kind_contract(text, sources):
    """The original declaration-kind map is distinct from logical export kinds."""
    original = text["src/Lean/OriginalConstKind.lean"]
    environment = text["src/Lean/Environment.lean"]
    extension = text["src/Lean/EnvExtension.lean"]
    if not re.search(r"^namespace Lean\s*$", original, re.M):
        raise ValueError("original constant-kind namespace drift")
    registration = re.search(
        r"(?:private )?builtin_initialize (\w+) : MapDeclarationExtension ConstantKind\s*←\s*"
        r"mkMapDeclarationExtension \(asyncMode := \.sync\)", original)
    if registration is None:
        raise ValueError("original constant-kind registration drift")
    variable = registration[1]
    if not re.search(
        r"structure MapDeclarationExtension \(α : Type\) extends "
        r"PersistentEnvExtension \(Name × α\) \(Name × α\) \(NameMap α\)", extension):
        raise ValueError("original constant-kind row type drift")
    map_extension = declaration(extension, "def", "mkMapDeclarationExtension")
    for fragment in [
        "let all := s.toArray.filter (fun (n, _) => env.contains (skipRealize := false) n)",
        "{ exported, server := exported, «private» := all }",
    ]:
        if fragment not in map_extension:
            raise ValueError("original constant-kind companion export drift: " + fragment)
    if "def NameMap (α : Type) := Std.TreeMap Name α Name.quickCmp" not in text["src/Lean/Data/NameMap/Basic.lean"]:
        raise ValueError("original constant-kind map order drift")
    add_decl = re.sub(r"\s+", " ", text["src/Lean/AddDecl.lean"])
    expected_insert = (
        f"if exportedInfo?.isSome then "
        f"if ({variable}.find? (asyncMode := .local) (← getEnv) name).isNone then "
        f"modifyEnv ({variable}.insert · name kind)"
    )
    if expected_insert not in add_decl:
        raise ValueError("original constant-kind logical-export binding drift")
    if f"{variable}.find? (asyncMode := .local) env declName" not in original:
        raise ValueError("original constant-kind lookup drift")

    body = declaration(environment, "inductive", "ConstantKind")
    constructors = [left or right for left, right in re.findall(r"\|\s*(?:«([^»]+)»|(\w+))", body)]
    if set(constructors) != {"defn", "thm", "axiom", "opaque", "quot", "induct", "ctor", "recursor"} or len(constructors) != 8:
        raise ValueError("original constant-kind constructor drift")
    if re.sub(r"\|\s*(?:«[^»]+»|\w+)", "", body).strip():
        raise ValueError("original constant-kind is no longer field-less")
    constants = re.findall(r"^\s*\|\s*(\w+)\b",
                           declaration(text["src/Lean/Declaration.lean"], "inductive", "ConstantInfo"), re.M)
    mapping = re.findall(r"\|\s*\.(\w+)\s+_\s*=>\s*\.(\w+)",
                         declaration(environment, "def", "ConstantKind.ofConstantInfo"))
    if len(mapping) != len(constants) or {name for name, _ in mapping} != set(constants):
        raise ValueError("original constant-kind conversion drift")
    expected = {constants.index(info): constructors.index(kind) for info, kind in mapping}

    def c_function(symbol):
        source = sources["stage0/stdlib/Lean/Environment.c"]
        start = re.search(r"^LEAN_EXPORT [^\n]+\b" + re.escape(symbol) + r"\([^;\n]*\)\{", source, re.M)
        if start is None:
            raise ValueError("missing compiled original-kind function: " + symbol)
        end = source.find("\nLEAN_EXPORT ", start.end())
        return source[start.start():end if end >= 0 else len(source)]

    compiled = c_function("l_Lean_ConstantKind_ofConstantInfo")
    cases = {}
    for tag, local, value in re.findall(
        r"case (\d+):\s*\{\s*uint8_t \w+;\s*(\w+) = (\d+);\s*return \2;", compiled):
        cases[int(tag)] = int(value)
    fallback = re.search(r"default:\s*\{\s*uint8_t \w+;\s*(\w+) = (\d+);\s*return \1;", compiled)
    missing = set(expected) - set(cases)
    if len(missing) != 1 or fallback is None:
        raise ValueError("compiled original-kind conversion shape drift")
    cases[missing.pop()] = int(fallback[2])
    if cases != expected:
        raise ValueError("compiled original-kind scalar tags drift")
    boxed = c_function("l_Lean_ConstantKind_ofConstantInfo___boxed")
    if "l_Lean_ConstantKind_ofConstantInfo(" not in boxed or not re.search(r"lean_box\(\w+\)", boxed):
        raise ValueError("compiled original-kind boxing drift")

    module = "Lean.OriginalConstKind"
    compiled_identity = re.findall(
        r"^LEAN_EXPORT lean_object\* l___private_Lean_OriginalConstKind_(\d+)__Lean_(" + re.escape(variable) + r");$",
        sources["stage0/stdlib/Lean/OriginalConstKind.c"], re.M)
    if len(compiled_identity) != 1:
        raise ValueError("compiled original-kind private identity drift")
    index, identifier = compiled_identity[0]
    lines = [
        "",
        f'pub const ORIGINAL_CONST_KIND_EXTENSION_MODULE: &str = "{module}";',
        f'pub const ORIGINAL_CONST_KIND_EXTENSION_DECLARATION: &str = "Lean.{identifier}";',
        f'pub const ORIGINAL_CONST_KIND_EXTENSION_PRIVATE_INDEX: u64 = {int(index)};',
    ]
    lines.extend(f"pub const ORIGINAL_CONST_KIND_{name.upper()}: usize = {tag};"
                 for tag, name in enumerate(constructors))
    return lines


def exported_axioms_contract(text, sources):
    """The axioms behind every exported declaration, one sorted table per module."""
    path, module = "src/Lean/Util/CollectAxioms.lean", "Lean.Util.CollectAxioms"
    source = text[path]
    if not re.search(
        r"^builtin_initialize exportedAxiomsExt :\s*"
        r"PersistentEnvExtension \(Name × Array Name\) \(Name × Array Name\) ExportedAxiomsState ←",
        source, re.M):
        raise ValueError("exported axioms registration drift")
    flat = re.sub(r"\s+", " ", source)
    for fragment in [
        "if (exportedEnv.find? name).isSome then names.push name",
        "return (name, ← CollectAxioms.collectAndGet s.find? name)",
        "let entries := entries.qsort fun a b => Name.quickLt a.1 b.1 .uniform entries",
        "let result := collected.toArray.qsort Name.lt",
        "if let some axs := extFind? env c then",
    ]:
        if fragment not in flat:
            raise ValueError("exported axioms table drift: " + fragment)
    identity = re.findall(
        r"^LEAN_EXPORT lean_object\* l___private_Lean_Util_CollectAxioms_(\d+)__Lean_(exportedAxiomsExt);$",
        sources["stage0/stdlib/Lean/Util/CollectAxioms.c"], re.M)
    if len(identity) != 1:
        raise ValueError("compiled exported axioms private identity drift")
    index, identifier = identity[0]
    return [
        "",
        f'pub const EXPORTED_AXIOMS_EXTENSION_MODULE: &str = "{module}";',
        f'pub const EXPORTED_AXIOMS_EXTENSION_DECLARATION: &str = "Lean.{identifier}";',
        f"pub const EXPORTED_AXIOMS_EXTENSION_PRIVATE_INDEX: u64 = {int(index)};",
    ]


def matcher_contract(text, sources):
    """Disjoint matchers use the pin's empty Overlaps map, including its bucket array."""
    info = text["src/Lean/Meta/Match/MatcherInfo.lean"]
    if (not re.search(r"structure DiscrInfo where\s+hName\? : Option Name := none\s+deriving", info)
            or not re.search(r"structure Overlaps where\s+map : Std.HashMap Nat \(Std.TreeSet Nat\) := \{\}\s+deriving", info)
            or "builtin_initialize extension : SimplePersistentEnvExtension Entry State" not in info
            or "{ exported, server := exported, «private» := all }" not in info):
        raise ValueError("matcher discriminant, overlap or export policy drift")
    c = sources["stage0/stdlib/Lean/Meta/Match/MatcherInfo.c"]
    def initializer(index):
        name = f"_init_l_Lean_Meta_Match_instInhabitedOverlaps_default___closed__{index}"
        body = re.search(rf"static lean_object\* {name}\(void\)\{{(.*?)\n\}}\n\}}", c, re.S)
        if body is None:
            raise ValueError(f"missing empty matcher overlap initializer {name}")
        return body[1]
    array = initializer(0)
    buckets = re.search(r"(\w+) = lean_box\(0\);\s+(\w+) = lean_unsigned_to_nat\((\d+)u\);\s+"
                        r"(\w+) = lean_mk_array\(\2, \1\);\s+return \4;", array)
    empty = re.search(r"(\w+) = lean_obj_once\([^\n]+_default___closed__0\);\s+"
                      r"(\w+) = lean_unsigned_to_nat\(0u\);\s+(\w+) = lean_alloc_ctor\(0, 2, 0\);\s+"
                      r"lean_ctor_set\(\3, 0, \2\);\s+lean_ctor_set\(\3, 1, \1\);\s+return \3;", initializer(1))
    if not buckets or not empty or not int(buckets[3]):
        raise ValueError("empty matcher overlap map layout drift")
    return [f"pub const MATCHER_EMPTY_BUCKETS: usize = {int(buckets[3])};"]


def render():
    reference = [line for line in (ROOT / "SUITE.lock").read_text().splitlines() if line.startswith("reference ")]
    if len(reference) != 1:
        raise ValueError("expected one Reference pin")
    pin = dict(item.split("=", 1) for item in reference[0].split()[2:])
    files = ["src/Lean/Class.lean", "src/Lean/Meta/Instances.lean", "src/Lean/ScopedEnvExtension.lean", "src/Lean/Attributes.lean", "src/Lean/Meta/Tactic/Simp/SimpTheorems.lean", "src/Lean/Meta/Tactic/Simp/Attr.lean", "src/Lean/ResolveName.lean", "src/Init/Prelude.lean", "src/Lean/Modifiers.lean", "src/Lean/EnvExtension.lean", "src/Lean/Meta/DiscrTree/Types.lean", "src/Lean/Expr.lean", "src/Lean/ReducibilityAttrs.lean", "src/Lean/Compiler/ExternAttr.lean", "src/Lean/Compiler/ImplementedByAttr.lean", "src/Lean/AuxRecursor.lean", "src/Lean/Structure.lean", "src/Lean/PrivateName.lean"]
    files.append("src/Lean/Compiler/NoncomputableAttr.lean")
    files.append("src/Lean/DefEqAttrib.lean")
    files.append("src/Lean/PrettyPrinter/Delaborator/Attributes.lean")
    files.append("src/Lean/PrettyPrinter/Delaborator/Basic.lean")
    files.append("src/Lean/KeyedDeclsAttribute.lean")
    files.append("src/Lean/Compiler/InlineAttrs.lean")
    files.append("src/Lean/Namespace.lean")
    files.append("stage0/stdlib/Lean/Namespace.c")
    files.append("src/Lean/Linter/Deprecated.lean")
    files.extend(["src/Lean/Parser/Extension.lean", "src/Lean/Parser/Basic.lean", "src/Lean/Parser/Types.lean"])
    files.append("src/Lean/Compiler/IR/UnboxResult.lean")
    files.append("src/Lean/Meta/Match/MatchPatternAttr.lean")
    matcher = "src/Lean/Meta/Match/MatcherInfo.lean"
    files.extend([matcher, "stage0/stdlib/Lean/Meta/Match/MatcherInfo.c"])
    files.append("src/Lean/Meta/Tactic/Symm.lean")
    files.append("src/Lean/Meta/Tactic/Ext.lean")
    congr_path = "src/Lean/Meta/Tactic/Simp/SimpCongrTheorems.lean"
    files.append(congr_path)
    files.append("src/Lean/Elab/App.lean")
    files.append("stage0/stdlib/Lean/AuxRecursor.c")
    files.append("src/Lean/Meta/CoeAttr.lean")
    files.extend([
        "src/Lean/Meta/Tactic/Grind/Extension.lean",
        "src/Lean/Meta/Tactic/Grind/Attr.lean",
        "src/Lean/Meta/Tactic/Grind/Theorems.lean",
        "src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean",
        "src/Lean/HeadIndex.lean",
        "stage0/stdlib/Lean/Meta/Tactic/Grind/Extension.c",
        "stage0/stdlib/Lean/Meta/Tactic/Grind/Attr.c",
        "stage0/stdlib/Lean/Meta/Tactic/Grind/EMatchTheorem.c",
        "stage0/stdlib/Lean/HeadIndex.c",
    ])
    files.append("src/Lean/Compiler/NeverExtractAttr.lean")
    files.append("src/Lean/Elab/ComputedFields.lean")
    files.append("src/Lean/ProjFns.lean")
    files.append("src/Lean/Meta/Coe.lean")
    files.extend(["src/Lean/Compiler/MetaAttr.lean", "stage0/stdlib/Lean/Compiler/MetaAttr.c"])
    files.append("src/Lean/Compiler/LCNF/ToImpure.lean")
    files.append("stage0/stdlib/Lean/Compiler/LCNF/ToImpure.c")
    files.extend([
        "src/Lean/OriginalConstKind.lean", "src/Lean/Environment.lean",
        "src/Lean/Declaration.lean", "src/Lean/AddDecl.lean",
        "src/Lean/Data/NameMap/Basic.lean",
        "stage0/stdlib/Lean/OriginalConstKind.c", "stage0/stdlib/Lean/Environment.c",
    ])
    files.append("src/Lean/Data/KVMap.lean")
    files.append("src/Lean/Elab/DeprecatedSyntax.lean")
    files.append("src/Lean/Compiler/CSimpAttr.lean")
    files.extend(["src/Lean/Util/CollectAxioms.lean", "stage0/stdlib/Lean/Util/CollectAxioms.c"])
    sources = {path: (VENDOR / path).read_text(encoding="utf-8") for path in files}
    text = {path: strip_comments(value) for path, value in sources.items()}
    lines = ["//! Generated by scripts/extract/gen_source_extension_contract.py; do not edit.",
             f"//! Reference: {pin['tag']} @ {pin['commit']}."]
    for path in files:
        digest = hashlib.sha256(sources[path].encode()).hexdigest()
        lines.append(f"//! {path}: sha256 {digest}")
    lines += ["#![allow(dead_code)]", ""]
    pointers = {"Name", "Array Nat", "Array InstanceKey", "Expr", "Nat", "Option Name", "Array SimpTheoremKey", "Array DiscrTree.Key", "Array Name", "Origin", "Array StructureFieldInfo", "Array StructureParentInfo", "Option Expr", "Option String"}
    pointers.update({"MatcherInfo", "Array AltParamInfo", "Option Nat", "Array DiscrInfo", "Overlaps", "SyntaxNodeKind"})
    for prefix, path, name in [
        ("CLASS", files[0], "ClassEntry"),
        ("INSTANCE", files[1], "InstanceEntry"),
        ("DEFAULT", files[1], "DefaultInstanceEntry"),
        ("SIMP_THM", files[4], "SimpTheorem"),
        ("EXT", "src/Lean/Meta/Tactic/Ext.lean", "ExtTheorem"),
        ("CONGR", congr_path, "SimpCongrTheorem"),
        ("STRUCTURE_FIELD", files[16], "StructureFieldInfo"),
        ("STRUCTURE_PARENT", files[16], "StructureParentInfo"),
        ("STRUCTURE", files[16], "StructureInfo"),
        ("DEPRECATION", "src/Lean/Linter/Deprecated.lean", "DeprecationEntry"),
        ("SYNTAX_DEPRECATION", "src/Lean/Elab/DeprecatedSyntax.lean", "SyntaxDeprecationEntry"),
        ("COE_FN", "src/Lean/Meta/CoeAttr.lean", "CoeFnInfo"),
        ("PROJECTION", "src/Lean/ProjFns.lean", "ProjectionFunctionInfo"),
        ("MATCHER_ENTRY", matcher, "Entry"),
        ("MATCHER_INFO", matcher, "MatcherInfo"),
        ("MATCHER_ALT", matcher, "AltParamInfo"),
        ("CSIMP", "src/Lean/Compiler/CSimpAttr.lean", "Entry"),
    ]:
        body = declaration(text[path], "structure", name)
        fields = re.findall(r"^\s+(\w+\??)\s*:\s*(.+?)(?:\s*:=.*)?$", body, re.M)
        if not fields:
            raise ValueError(f"no fields for {name}")
        ptr, scalar = 0, 0
        for field, ty in fields:
            ty = ty.strip()
            field = re.sub(r"([a-z])([A-Z])", r"\1_\2", field).replace("?", "_OPTION").upper()
            if ty in pointers:
                lines.append(f"pub const {prefix}_{field}: usize = {ptr};")
                ptr += 1
            elif ty in {"AttributeKind", "Bool", "BinderInfo", "CoeFnType"}:
                lines.append(f"pub const {prefix}_{field}_SCALAR: usize = {scalar};")
                scalar += 1
            else:
                raise ValueError(f"unsupported {name} field type {ty!r}")
        lines += [f"pub const {prefix}_POINTERS: usize = {ptr};", f"pub const {prefix}_SCALAR_BYTES: usize = {scalar};", ""]
    projection = text["src/Lean/ProjFns.lean"]
    projection_fields = re.findall(r"^\s+(\w+)\s*:\s*(\w+)\s*$", declaration(projection, "structure", "ProjectionFunctionInfo"), re.M)
    if projection_fields != [("ctorName", "Name"), ("numParams", "Nat"), ("i", "Nat"), ("fromClass", "Bool")]:
        raise ValueError(f"projection function schema drift: {projection_fields}")
    projection_namespace = re.search(r"^namespace (Lean)\s*$", projection, re.M)
    projection_registration = re.search(
        r"^builtin_initialize (\w+) : MapDeclarationExtension ProjectionFunctionInfo ←\s*mkMapDeclarationExtension(?:\s*\(logWrites\s*:=\s*true\))?\s*$",
        projection,
        re.M,
    )
    if projection_namespace is None or projection_registration is None:
        raise ValueError("projection function extension registration drift")
    if not re.search(r"^structure MapDeclarationExtension \(α : Type\) extends PersistentEnvExtension \(Name × α\) \(Name × α\) \(NameMap α\)", text["src/Lean/EnvExtension.lean"], re.M):
        raise ValueError("projection declaration map payload drift")
    lines.append(f'pub const PROJECTION_EXTENSION: &str = "{projection_namespace[1]}.{projection_registration[1]}";')
    for path, name, prefix in [(files[2], "Entry", "SCOPE"), (files[3], "AttributeKind", "ATTRIBUTE")]:
        body = declaration(text[path], "inductive", name)
        tags = re.findall(r"\|\s+(\w+)", body)
        expected = ["global", "scoped"] if prefix == "SCOPE" else ["global", "local", "scoped"]
        if set(tags) != set(expected) or len(tags) != len(expected):
            raise ValueError(f"unsupported {name} inventory: {tags}")
        for index, tag in enumerate(tags):
            lines.append(f"pub const {prefix}_{tag.upper()}: u8 = {index};")
    for name, prefix, expected in [
        ("SimpEntry", "SIMP_ENTRY", ["thm", "toUnfold", "toUnfoldThms"]),
        ("Origin", "SIMP_ORIGIN", ["decl", "fvar", "stx", "other"]),
    ]:
        body = declaration(text[files[4]], "inductive", name)
        tags = re.findall(r"\|\s+(\w+)", body)
        if tags != expected:
            raise ValueError(f"unsupported {name} inventory: {tags}")
        for index, tag in enumerate(tags):
            tag = re.sub(r"([a-z])([A-Z])", r"\1_\2", tag).upper()
            lines.append(f"pub const {prefix}_{tag}: u8 = {index};")
    origin = declaration(text[files[4]], "inductive", "Origin")
    if not re.search(r"\| decl \(declName : Name\) \(post := true\) \(inv := false\)", origin):
        raise ValueError("simp declaration origin layout drift")
    lines += ["pub const SIMP_ORIGIN_DECL_NAME: usize = 0;",
              "pub const SIMP_ORIGIN_DECL_POINTERS: usize = 1;",
              "pub const SIMP_ORIGIN_DECL_POST_SCALAR: usize = 0;",
              "pub const SIMP_ORIGIN_DECL_INV_SCALAR: usize = 1;"]
    simp = declaration(text[files[4]], "inductive", "SimpEntry")
    for pattern in [r"thm\s*:\s*SimpTheorem → SimpEntry", r"toUnfold\s*:\s*Name → SimpEntry", r"toUnfoldThms\s*:\s*Name → Array Name → SimpEntry"]:
        if not re.search(pattern, simp):
            raise ValueError("simp entry payload layout drift")
    if not re.search(r"abbrev SimpExtension := SimpleScopedEnvExtension SimpEntry SimpTheorems", text[files[4]]):
        raise ValueError("simp scope wrapper drift")
    if not re.search(r'builtin_initialize simpExtension : SimpExtension ← registerSimpAttr `simp', text[files[5]]):
        raise ValueError("default simp extension moved")
    lines.append('pub const SIMP_EXTENSION: &str = "Lean.Meta.simpExtension";')
    for path, namespace, variable, row, mode in [
        (files[0], "Lean", "classExtension", "ClassEntry", "SimplePersistentEnvExtension"),
        (files[1], "Lean.Meta", "instanceExtension", "InstanceEntry", "SimpleScopedEnvExtension"),
        (files[1], "Lean.Meta", "defaultInstanceExtension", "DefaultInstanceEntry", "SimplePersistentEnvExtension"),
    ]:
        if not re.search(r"\bnamespace " + re.escape(namespace) + r"\b", text[path]):
            raise ValueError(f"namespace moved: {namespace}")
        if not re.search(r"builtin_initialize\s+" + variable + r"\s*:\s*" + mode + r"\s+" + row + r"\b", text[path]):
            raise ValueError(f"extension schema moved: {variable}")
        prefix = {"classExtension": "CLASS", "instanceExtension": "INSTANCE", "defaultInstanceExtension": "DEFAULT"}[variable]
        lines.append(f'pub const {prefix}_EXTENSION: &str = "{namespace}.{variable}";')
    # `export A (x)` aliases: each entry is `AliasEntry := Name × Name`, a `Prod`
    # whose two fields are object pointers, alias first, then the declaration.
    resolve = text[files[6]]
    if not re.search(r"^namespace Lean\b", resolve, re.M):
        raise ValueError("namespace moved: Lean (ResolveName)")
    if not re.search(r"^abbrev AliasEntry := Name × Name\s*$", resolve, re.M):
        raise ValueError("alias entry layout drift")
    if not re.search(r"builtin_initialize\s+aliasExtension\s*:\s*SimplePersistentEnvExtension\s+AliasEntry\b", resolve):
        raise ValueError("extension schema moved: aliasExtension")
    if not re.search(r"def addAlias \(env : Environment\) \(a : Name\) \(e : Name\) : Environment :=\s*\n\s*aliasExtension\.addEntry env \(a, e\)", resolve):
        raise ValueError("alias entry order drift")
    lines.append('pub const ALIAS_EXTENSION: &str = "Lean.aliasExtension";')
    prod = declaration(text[files[7]], "structure", "Prod (α : Type u) (β : Type v) where")
    fields = [line.strip() for line in prod.splitlines() if line.strip()]
    if fields != ["mk ::", "fst : α", "snd : β"]:
        raise ValueError(f"Prod layout drift: {fields}")
    lines += ["pub const PROD_FST: usize = 0;", "pub const PROD_SND: usize = 1;",
              "pub const PROD_POINTERS: usize = 2;", "pub const PROD_SCALAR_BYTES: usize = 0;"]
    # `protected` declarations: `protectedExt` is a `TagDeclarationExtension`, a
    # `SimplePersistentEnvExtension Name NameSet`, so each olean entry is one `Name`
    # object, the tagged declaration. `isProtected env n` asks exactly that tag, and
    # name resolution consults it for an atomic identifier (ResolveName.lean).
    modifiers = text[files[8]]
    if not re.search(r"^namespace Lean\b", modifiers, re.M):
        raise ValueError("namespace moved: Lean (Modifiers)")
    if not re.search(r"builtin_initialize\s+protectedExt\s*:\s*TagDeclarationExtension\s*←\s*mkTagDeclarationExtension\s*$", modifiers, re.M):
        raise ValueError("extension schema moved: protectedExt")
    if not re.search(r"def addProtected \(env : Environment\) \(n : Name\) : Environment :=\s*\n\s*protectedExt\.tag env n\s*$", modifiers, re.M):
        raise ValueError("protected tagging drift")
    if not re.search(r"def isProtected \(env : Environment\) \(n : Name\) : Bool :=\s*\n\s*protectedExt\.isTagged env n\s*$", modifiers, re.M):
        raise ValueError("protected query drift")
    extension = text[files[9]]
    if not re.search(r"^(@\[expose\] )?def TagDeclarationExtension := SimplePersistentEnvExtension Name NameSet\s*$", extension, re.M):
        raise ValueError("tag declaration extension entry type drift")
    tag = declaration(extension, "def", "mkTagDeclarationExtension")
    if not re.search(r"addEntryFn\s*:=\s*fun s n => s\.insert n", tag):
        raise ValueError("tag declaration entry drift")
    if not re.search(r"\(ext\.getModuleEntries env modIdx\)\.binSearchContains declName Name\.quickLt", extension):
        raise ValueError("tag declaration lookup drift: protection is no longer the declaring module's tag")
    lines.append('pub const PROTECTED_EXTENSION: &str = "Lean.protectedExt";')
    # Auxiliary recursors use the same Name tag-array representation. These
    # tags are generated internally, not provided by a user-settable attribute.
    auxiliary = text[files[15]]
    if not re.search(r"^namespace Lean\b", auxiliary, re.M):
        raise ValueError("namespace moved: Lean (AuxRecursor)")
    if not re.search(r"builtin_initialize\s+auxRecExt\s*:\s*TagDeclarationExtension\s*←\s*mkTagDeclarationExtension\s*\(asyncMode := \.async \.mainEnv\)(?:\s*\(logWrites := true\))?\s*$", auxiliary, re.M):
        raise ValueError("extension schema moved: auxRecExt")
    if not re.search(r"def markAuxRecursor \(env : Environment\) \(declName : Name\) : Environment :=\s*\n\s*auxRecExt\.tag env declName\s*$", auxiliary, re.M):
        raise ValueError("auxiliary recursor tagging drift")
    if not re.search(r"def isAuxRecursor \(env : Environment\) \(declName : Name\) : Bool :=\s*\n\s*auxRecExt\.isTagged env declName", auxiliary):
        raise ValueError("auxiliary recursor query drift")
    lines.append('pub const AUX_RECURSOR_EXTENSION: &str = "Lean.auxRecExt";')
    # The compiler's no-confusion map stores (Name × NoConfusionInfo), not
    # the Name-only tags of auxRecExt. Both alternatives contain only Nats.
    registration = re.search(
        r"^builtin_initialize (\w+) : MapDeclarationExtension NoConfusionInfo ←\s*"
        r"mkMapDeclarationExtension \(asyncMode := \.mainOnly\) \(logWrites := true\)\s*$",
        auxiliary, re.M)
    if registration is None or not re.search(
            rf"^\s*{registration[1]}\.insert env n info\s*$", auxiliary, re.M):
        raise ValueError("no-confusion map registration drift")
    lines.append(f'pub const NO_CONFUSION_EXTENSION: &str = "Lean.{registration[1]}";')
    constructors = declaration(auxiliary, "inductive", "NoConfusionInfo").splitlines()
    constructors = [row.strip() for row in constructors if row.strip()]
    expected = {"regular": ["arity", "lhs", "rhs"], "perCtor": ["arity", "fields"]}
    if len(constructors) != len(expected):
        raise ValueError("no-confusion constructor count drift")
    for index, row in enumerate(constructors):
        shape = re.fullmatch(r"\| (\w+)((?: \(\w+ : Nat\))+)", row)
        if shape is None or shape[1] not in expected:
            raise ValueError(f"unknown no-confusion constructor: {row}")
        fields = re.findall(r"\((\w+) : Nat\)", shape[2])
        if fields != expected.pop(shape[1]):
            raise ValueError(f"no-confusion field drift: {row}")
        prefix = "NO_CONFUSION_" + re.sub(r"([a-z])([A-Z])", r"\1_\2", shape[1]).upper()
        lines.append(f"pub const {prefix}: u8 = {index};")
        lines.append(f"pub const {prefix}_POINTERS: usize = {len(fields)};")
        for slot, field in enumerate(fields):
            lines.append(f"pub const {prefix}_{field.upper()}: usize = {slot};")
    # Noncomputable declarations use the same checked Name tag-array contract.
    # This extension removes executable code; it never supplies proof authority.
    noncomputable = text[files[18]]
    if not re.search(r"^namespace Lean\b", noncomputable, re.M):
        raise ValueError("namespace moved: Lean (NoncomputableAttr)")
    if not re.search(r"builtin_initialize\s+noncomputableExt\s*:\s*TagDeclarationExtension\s*←\s*mkTagDeclarationExtension\s*\(asyncMode := \.sync\)\s*$", noncomputable, re.M):
        raise ValueError("extension schema moved: noncomputableExt")
    if not re.search(r"def addNoncomputable \(env : Environment\) \(declName : Name\) : Environment :=\s*\n\s*noncomputableExt\.tag env declName\s*$", noncomputable, re.M):
        raise ValueError("noncomputable tagging drift")
    if not re.search(r"noncomputableExt\.isTagged \(asyncMode := asyncMode\) env declName", noncomputable):
        raise ValueError("noncomputable query drift")
    lines.append('pub const NONCOMPUTABLE_EXTENSION: &str = "Lean.noncomputableExt";')
    # registerTagAttribute uses the declaration's full name as its persistent
    # extension identity. These two attributes export Name arrays in quickLt order.
    attributes = text[files[3]]
    defeq = text[files[19]]
    if not re.search(r"^namespace Lean\b", defeq, re.M):
        raise ValueError("namespace moved: Lean (DefEqAttrib)")
    if not re.search(r"\(ref : Name := by exact decl_name%\)", attributes):
        raise ValueError("tag attribute's default persistence identity drift")
    tag_attribute = declaration(attributes, "def", "registerTagAttribute")
    for fragment in ["name            := ref", "PersistentEnvExtension Name Name NameSet", "qsort Name.quickLt"]:
        if fragment not in tag_attribute:
            raise ValueError("tag attribute persistence layout drift: " + fragment)
    for attribute, prefix in [("defeq", "DEFEQ"), ("backward_defeq", "BACKWARD_DEFEQ")]:
        match = re.search(r"builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+`" + attribute + r"\b", defeq)
        if match is None:
            raise ValueError("defeq attribute registration moved: " + attribute)
        lines.append(f'pub const {prefix}_EXTENSION: &str = "Lean.{match[1]}";')
    if "backwardDefeqAttr.setTag declName" not in defeq:
        raise ValueError("defeq no longer implies backward_defeq")

    unbox = text["src/Lean/Compiler/IR/UnboxResult.lean"]
    namespace = re.search(r"^namespace (Lean\.IR\.UnboxResult)\s*$", unbox, re.M)
    registration = re.search(r"builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+`unbox\b", unbox)
    if namespace is None or registration is None:
        raise ValueError("unbox attribute registration drift")
    for fragment in ["ConstantInfo.inductInfo v", "if v.isRec then throwError", "unboxAttr.hasTag env n"]:
        if fragment not in unbox:
            raise ValueError("unbox attribute validation/query drift: " + fragment)
    lines.append(f'pub const UNBOX_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    never_extract = text["src/Lean/Compiler/NeverExtractAttr.lean"]
    namespace = re.search(r"^namespace (Lean)\s*$", never_extract, re.M)
    registration = re.search(
        r'builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+'
        r'\x60never_extract\s+"[^"]*"\s*(?=partial def)', never_extract)
    if namespace is None or registration is None:
        raise ValueError("never_extract tag registration or default validator drift")
    for fragment in ["neverExtractAttr.hasTag env n", "n.isInternal && visit n.getPrefix"]:
        if fragment not in never_extract:
            raise ValueError("never_extract query inheritance drift: " + fragment)
    lines.append(f'pub const NEVER_EXTRACT_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    # Elaboration coercion expansion is an owned boolean tag, separate from
    # the scoped CoeFnInfo printer metadata in CoeAttr.lean.
    coe_decl = text["src/Lean/Meta/Coe.lean"]
    namespace = re.search(r"^namespace (Lean\.Meta)\s*$", coe_decl, re.M)
    registration = re.search(
        r'builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+'
        r'\x60coe_decl\s+"[^"]*"\s*(?=def isCoeDecl)', coe_decl)
    if namespace is None or registration is None:
        raise ValueError("coe_decl tag registration or default validator drift")
    if f"{registration[1]}.hasTag env declName" not in coe_decl:
        raise ValueError("coe_decl exact tag membership query drift")
    lines.append(f'pub const COE_DECL_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    tagged_return = text["src/Lean/Compiler/LCNF/ToImpure.lean"]
    namespace = re.search(r"^namespace (Lean\.Compiler\.LCNF)\s*$", tagged_return, re.M)
    registration = re.search(
        r'builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+'
        r'\x60tagged_return\s+"[^"]*"\s*(?=structure BuilderState)', tagged_return)
    if namespace is None or registration is None:
        raise ValueError("tagged_return tag registration or default validator drift")
    for fragment in [f"{registration[1]}.hasTag (← getEnv) decl.name",
                     "if resultType.isScalar then", "resultType := ImpureType.tagged"]:
        if fragment not in tagged_return:
            raise ValueError("tagged_return result ABI/query drift: " + fragment)
    # The module's default visibility makes this TagAttribute private. Derive
    # its numeric private-name component from the compiled declaration, as for
    # the sparse cases-on extension below; a dotted string would not roundtrip.
    module = Path("src/Lean/Compiler/LCNF/ToImpure.lean").with_suffix("").relative_to("src").as_posix().replace("/", ".")
    compiled_tagged_return = re.findall(
        r"^LEAN_EXPORT lean_object\* l___private_" + re.escape(module.replace(".", "_"))
        + r"_(\d+)__" + re.escape(namespace[1].replace(".", "_"))
        + r"_(" + re.escape(registration[1]) + r");$",
        sources["stage0/stdlib/Lean/Compiler/LCNF/ToImpure.c"], re.M)
    if len(compiled_tagged_return) != 1:
        raise ValueError("compiled private tagged_return extension identity drift")
    index, identifier = compiled_tagged_return[0]
    lines += [
        f'pub const TAGGED_RETURN_EXTENSION_MODULE: &str = "{module}";',
        f'pub const TAGGED_RETURN_EXTENSION_DECLARATION: &str = "{namespace[1]}.{identifier}";',
        f'pub const TAGGED_RETURN_EXTENSION_PRIVATE_INDEX: u64 = {int(index)};',
    ]

    computed_fields = text["src/Lean/Elab/ComputedFields.lean"]
    namespace = re.search(r"^namespace (Lean\.Elab\.ComputedFields)\s*$", computed_fields, re.M)
    registration = re.search(r"builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+`computed_field\b", computed_fields)
    if namespace is None or registration is None:
        raise ValueError("computed_field tag registration drift")
    for fragment in ["unless (← getOptions).getBool `elaboratingComputedFields do",
                     "computedFieldAttr.hasTag (← getEnv) computedFieldName"]:
        if fragment not in computed_fields:
            raise ValueError("computed_field validation/query drift: " + fragment)
    lines.append(f'pub const COMPUTED_FIELD_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    match_pattern = text["src/Lean/Meta/Match/MatchPatternAttr.lean"]
    namespace = re.search(r"^namespace (Lean)\s*$", match_pattern, re.M)
    registration = re.search(
        r"builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+(?:\(logWrites\s*:=\s*true\)\s+)?`match_pattern\b",
        match_pattern,
    )
    if namespace is None or registration is None:
        raise ValueError("match_pattern attribute registration drift")
    for fragment in ["withExporting (isExporting := !isPrivateName declName)", "if !(← getConstInfo declName).isDefinition then"]:
        if fragment not in match_pattern:
            raise ValueError("match_pattern definition visibility validation drift: " + fragment)
    lines.append(f'pub const MATCH_PATTERN_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    # Symmetry stores chronological ScopedEnvExtension.Entry wrappers around
    # Prod(Name, Array DiscrTree.Key), with the default declaration-derived name.
    symm = text["src/Lean/Meta/Tactic/Symm.lean"]
    namespace = re.search(r"^namespace (Lean\.Meta\.Symm)\s*$", symm, re.M)
    registration = re.search(
        r"builtin_initialize\s+(\w+)\s*:\s*SimpleScopedEnvExtension\s+"
        r"\(Name × Array DiscrTree\.Key\)\s+\(DiscrTree Name\)\s*←\s*"
        r"registerSimpleScopedEnvExtension\s*\{\s*"
        r"addEntry := fun dt \(n, ks\) => dt\.insertKeyValue ks n\s*"
        r"initial := \{\}\s*\}", symm)
    if namespace is None or registration is None:
        raise ValueError("symm extension identity or scoped Prod(Name, Array Key) layout drift")
    scoped = text["src/Lean/ScopedEnvExtension.lean"]
    descriptor = declaration(scoped, "structure", "SimpleScopedEnvExtension.Descr")
    registrar = declaration(scoped, "def", "registerSimpleScopedEnvExtension")
    for pattern in [
        r"name\s*:\s*Name := by exact decl_name%",
        r"exportEntry\?\s*:\s*Environment → α → OLeanEntries \(Option α\) := fun _ a => \.uniform \(some a\)",
    ]:
        if re.search(pattern, descriptor) is None:
            raise ValueError("simple scoped extension descriptor drift: " + pattern)
    for pattern in [r"name\s*:=\s*descr.name", r"toOLeanEntry\s*:=\s*id",
                    r"ofOLeanEntry\s*:=\s*fun _ a => return a",
                    r"exportEntry\?\s*:=\s*descr.exportEntry\?"]:
        if re.search(pattern, registrar) is None:
            raise ValueError("simple scoped extension persistence drift: " + pattern)
    lines.append(f'pub const SYMM_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    # Extensionality stores chronological ScopedEnvExtension.Entry wrappers around
    # ExtTheorem(declName : Name, priority : Nat, keys : Array DiscrTree.Key).
    ext = text["src/Lean/Meta/Tactic/Ext.lean"]
    namespace = re.search(r"^namespace (Lean\.Meta\.Ext)\s*$", ext, re.M)
    registration = re.search(
        r"builtin_initialize\s+(\w+)\s*:\s*SimpleScopedEnvExtension\s+"
        r"ExtTheorem\s+ExtTheorems\s*←\s*"
        r"registerSimpleScopedEnvExtension\s*\{\s*"
        r"addEntry := fun \{ tree, erased \} thm =>\s*"
        r"\{ tree := tree\.insertKeyValue thm\.keys thm, erased := erased\.erase thm\.declName \}\s*"
        r"initial := \{\}\s*\}", ext)
    if namespace is None or registration is None:
        raise ValueError("ext extension identity or scoped ExtTheorem layout drift")
    lines.append(f'pub const EXT_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    congr = text[congr_path]
    namespace = re.search(r"^namespace (Lean\.Meta)\s*$", congr, re.M)
    registration = re.search(
        r"builtin_initialize\s+(\w+)\s*:\s*SimpleScopedEnvExtension\s+"
        r"SimpCongrTheorem\s+SimpCongrTheorems\s*←\s*"
        r"registerSimpleScopedEnvExtension\s*\{\s*"
        r"initial\s*:=\s*\{\}\s*addEntry\s*:=\s*addSimpCongrTheoremEntry\s*"
        r"finalizeImport\s*:=\s*fun s => \{ s with lemmas := s\.lemmas\.switch \}\s*\}",
        congr,
    )
    if namespace is None or registration is None:
        raise ValueError("congr extension identity or scoped SimpCongrTheorem layout drift")
    lines.append(f'pub const CONGR_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    # Coercion delaboration uses the same chronological global scope wrapper,
    # carrying Prod(Name, CoeFnInfo). Its type enum occupies a scalar byte in
    # the info structure; the two Nat fields remain object slots.
    coe = text["src/Lean/Meta/CoeAttr.lean"]
    namespace = re.search(r"^namespace (Lean\.Meta)\s*$", coe, re.M)
    registration = re.search(
        r"initialize\s+(\w+)\s*:\s*SimpleScopedEnvExtension\s+"
        r"\(Name × CoeFnInfo\)\s+\(NameMap CoeFnInfo\)\s*←\s*"
        r"registerSimpleScopedEnvExtension\s*\{\s*"
        r"addEntry := fun st \(n, i\) => st\.insert n i\s*"
        r"initial := \{\}\s*\}", coe)
    if namespace is None or registration is None:
        raise ValueError("coercion extension identity or scoped Prod(Name, CoeFnInfo) layout drift")
    tags = constructor_fields(declaration(coe, "inductive", "CoeFnType"))
    if tags != [("coe", []), ("coeFun", []), ("coeSort", [])]:
        raise ValueError(f"coercion function type inventory drift: {tags}")
    for index, (tag, _) in enumerate(tags):
        tag = re.sub(r"([a-z])([A-Z])", r"\1_\2", tag).upper()
        lines.append(f"pub const COE_FN_{tag}: u8 = {index};")
    for fragment in ["fnInfo.paramInfo.findIdx? (·.binderInfo.isExplicit)",
                     "numArgs := coercee + 1, coercee, type := .coe",
                     "unless kind == .global do", "coeExt.addEntry env (name, info)"]:
        if fragment not in coe:
            raise ValueError("coercion attribute registration drift: " + fragment)
    lines.append(f'pub const COE_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    # `elab_as_elim` uses the same sorted module-owned Name tag array, with
    # dependent-eliminator header validation before its source registration.
    app = text["src/Lean/Elab/App.lean"]
    namespace = re.search(r"^namespace (Lean\.Elab\.Term)\s*$", app, re.M)
    registration = re.search(r"builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+`elab_as_elim\b", app)
    if namespace is None or registration is None:
        raise ValueError("elab_as_elim attribute registration drift")
    for fragment in ["(applicationTime := .afterCompilation)", "hasOptAutoParams info.type",
                     "discard <| getElabElimInfo declName"]:
        if fragment not in app:
            raise ValueError("elab_as_elim registration validation drift: " + fragment)
    lines.append(f'pub const ELAB_AS_ELIM_EXTENSION: &str = "{namespace[1]}.{registration[1]}";')

    # The delaborator's tag attributes, through the same `registerTagAttribute` persistence:
    # structures printed `⟨…⟩`, and functions never printed with field notation.
    delab_attributes = text[files[20]]
    if not re.search(r"^namespace Lean\b", delab_attributes, re.M):
        raise ValueError("namespace moved: Lean (Delaborator/Attributes)")
    for attribute, prefix in [("pp_using_anonymous_constructor", "PP_ANONYMOUS_CONSTRUCTOR"), ("pp_nodot", "PP_NODOT")]:
        match = re.search(r"builtin_initialize\s+(\w+)\s*:\s*TagAttribute\s*←\s*registerTagAttribute\s+`" + attribute + r"\b", delab_attributes)
        if match is None:
            raise ValueError("delaborator attribute registration moved: " + attribute)
        lines.append(f'pub const {prefix}_EXTENSION: &str = "Lean.{match[1]}";')
    # `app_unexpander` is a `KeyedDeclsAttribute`: a scoped extension, named by the attribute's
    # declaration, whose entries are the scope-wrapped `OLeanEntry` (key, declaration).
    keyed = text[files[22]]
    if not re.search(r"^namespace Lean\s*\nnamespace KeyedDeclsAttribute\b", keyed, re.M):
        raise ValueError("namespace moved: Lean.KeyedDeclsAttribute")
    if not re.search(r"^abbrev Key := Name\s*$", keyed, re.M):
        raise ValueError("keyed attribute key type drift")
    entry = [line.strip() for line in declaration(keyed, "structure", "OLeanEntry").splitlines() if line.strip()]
    if entry != ["key      : Key", "declName : Name", "deriving Inhabited"]:
        raise ValueError(f"keyed attribute OLeanEntry layout drift: {entry}")
    if not re.search(r"protected unsafe def init \{γ\} \(df : Def γ\) \(attrDeclName : Name := by exact decl_name%\) : IO \(KeyedDeclsAttribute γ\) := do\s*\n\s*let tableRef ← IO\.mkRef \(\{\} : Table γ\)\s*\n\s*let ext : Extension γ ← registerScopedEnvExtension \{\s*\n\s*name\s*:= attrDeclName", keyed):
        raise ValueError("keyed attribute persistence drift")
    delab = text[files[21]]
    if not re.search(r"^namespace Lean\.PrettyPrinter\.Delaborator\b", delab, re.M):
        raise ValueError("namespace moved: Lean.PrettyPrinter.Delaborator")
    if not re.search(r"unsafe builtin_initialize appUnexpanderAttribute : KeyedDeclsAttribute Unexpander ←\s*KeyedDeclsAttribute\.init \{\s*\n\s*name\s*:= `app_unexpander,", delab):
        raise ValueError("app_unexpander registration drift")
    lines.append('pub const APP_UNEXPANDER_EXTENSION: &str = "Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute";')
    lines += ["pub const KEYED_ENTRY_KEY: usize = 0;", "pub const KEYED_ENTRY_DECL_NAME: usize = 1;",
              "pub const KEYED_ENTRY_POINTERS: usize = 2;"]

    # Private structure metadata uses the pin's fixed numeric private-name
    # component, not a string "0". Its row has physical field order separately
    # from fieldInfo's Name.quickLt order and parentInfo's extends order.
    structure = text[files[16]]
    if not re.search(r"^namespace Lean\b", structure, re.M):
        raise ValueError("namespace moved: Lean (Structure)")
    if not re.search(r"private builtin_initialize structureExt\s*:\s*PersistentEnvExtension StructureInfo StructureInfo \(Unit × StructureState\)", structure):
        raise ValueError("structure extension registration drift")
    if not re.search(r"exportEntriesFn\s*:=\s*fun \(_, s\) => s\.map\.toArray \|>\.map \(·\.snd\) \|>\.qsort StructureInfo\.lt", structure):
        raise ValueError("structure export ordering drift")
    if not re.search(r"Name\.quickLt i₁\.fieldName i₂\.fieldName", structure):
        raise ValueError("structure field ordering drift")
    private = text[files[17]]
    if not re.search(r"def privateHeader : Name := \x60_private", private):
        raise ValueError("private name header drift")
    if not re.search(r"def mkPrivateNameCore \(mainModule : Name\) \(n : Name\) : Name :=\s*Name\.mkNum \(privateHeader \+\+ mainModule\) 0 \+\+ n", private):
        raise ValueError("private name numeric-component drift")
    binder = re.findall(r"^\s*\|\s*(\w+)", declaration(text[files[11]], "inductive", "BinderInfo"), re.M)
    if binder != ["default", "implicit", "strictImplicit", "instImplicit"]:
        raise ValueError(f"BinderInfo constructor drift: {binder}")
    for index, tag in enumerate(binder):
        tag = re.sub(r"(?<!^)([A-Z])", r"_\1", tag).upper()
        lines.append(f"pub const BINDER_{tag}: u8 = {index};")
    lines += [
        'pub const STRUCTURE_EXTENSION: &str = "_private.Lean.Structure.0.Lean.structureExt";',
        'pub const STRUCTURE_EXTENSION_MODULE: &str = "Lean.Structure";',
        'pub const STRUCTURE_EXTENSION_DECLARATION: &str = "Lean.structureExt";',
        'pub const STRUCTURE_EXTENSION_PRIVATE_INDEX: u64 = 0;',
        'pub const STRUCTURE_PRIVATE_HEADER: &str = "_private";',
    ]
    namespaces = text["src/Lean/Namespace.lean"]
    if not re.search(r"^namespace Lean\s*$", namespaces, re.M):
        raise ValueError("namespace extension namespace drift")
    namespace_decl = re.search(
        r"(?:private )?builtin_initialize (\w+) : PersistentEnvExtension Name Name State", namespaces)
    if namespace_decl is None:
        raise ValueError("namespace extension declaration or entry type drift")
    if not re.search(r"let entries := s\.map₂\.toArray\.map \(·\.1\)\s+entries\.qsort \(·\.quickLt\)", namespaces):
        raise ValueError("namespace export array or ordering drift")
    compiled_namespace = re.findall(
        r"^LEAN_EXPORT lean_object\* l___private_Lean_Namespace_(\d+)__Lean_(\w+);$",
        sources["stage0/stdlib/Lean/Namespace.c"], re.M)
    if len(compiled_namespace) != 1 or compiled_namespace[0][1] != namespace_decl[1]:
        raise ValueError("compiled private namespace extension identity drift")
    index, identifier = compiled_namespace[0]
    module = Path("src/Lean/Namespace.lean").with_suffix("").relative_to("src").as_posix().replace("/", ".")
    lines += [
        f'pub const NAMESPACE_EXTENSION_MODULE: &str = "{module}";',
        f'pub const NAMESPACE_EXTENSION_DECLARATION: &str = "Lean.{identifier}";',
        f'pub const NAMESPACE_EXTENSION_PRIVATE_INDEX: u64 = {int(index)};',
    ]
    # Sparse constructor eliminators use a PRIVATE TagDeclarationExtension.
    # Derive the numeric private-name component from the compiled declaration;
    # never parse the displayed ".0." as a string-valued Name component.
    sparse = re.search(r"private builtin_initialize (\w+)\s*:\s*TagDeclarationExtension\s*←\s*mkTagDeclarationExtension\s*\(asyncMode := \.async \.mainEnv\)", auxiliary)
    if sparse is None:
        raise ValueError("sparse cases-on tag extension registration drift")
    for method, operation in [("markSparseCasesOn", "tag"), ("isSparseCasesOn", "isTagged")]:
        body = declaration(auxiliary, "def", method)
        if re.search(re.escape(sparse[1]) + r"\." + operation + r" env declName", body) is None:
            raise ValueError("sparse cases-on tag/query drift: " + method)
    module = Path("src/Lean/AuxRecursor.lean").with_suffix("").relative_to("src").as_posix().replace("/", ".")
    compiled_sparse = re.findall(
        r"^LEAN_EXPORT lean_object\* l___private_" + re.escape(module.replace(".", "_")) + r"_(\d+)__Lean_(" + re.escape(sparse[1]) + r");$",
        sources["stage0/stdlib/Lean/AuxRecursor.c"], re.M)
    if len(compiled_sparse) != 1:
        raise ValueError("compiled private sparse cases-on extension identity drift")
    index, identifier = compiled_sparse[0]
    lines += [
        f'pub const SPARSE_CASES_ON_EXTENSION_MODULE: &str = "{module}";',
        f'pub const SPARSE_CASES_ON_EXTENSION_DECLARATION: &str = "Lean.{identifier}";',
        f'pub const SPARSE_CASES_ON_EXTENSION_PRIVATE_INDEX: u64 = {int(index)};',
    ]

    # Meta annotations and the private executable closure are distinct Name
    # journals. Derive both private identities from compiled declarations.
    meta = text["src/Lean/Compiler/MetaAttr.lean"]
    if not re.search(r"^namespace Lean\s*$", meta, re.M):
        raise ValueError("meta extension namespace drift")
    if not re.search(r"private builtin_initialize metaExt\s*:\s*TagDeclarationExtension\s*←\s*mkTagDeclarationExtension\s*\(asyncMode := \.async \.mainEnv\)", meta):
        raise ValueError("meta annotation extension registration drift")
    for method, operation in [("markMeta", "tag"), ("isMarkedMeta", "isTagged")]:
        if re.search(r"metaExt\." + operation + r" env declName", declaration(meta, "def", method)) is None:
            raise ValueError("meta annotation tag/query drift: " + method)
    for fragment in [
        "private builtin_initialize declMetaExt : SimplePersistentEnvExtension Name NameSet",
        "addImportedFn := fun _ => {}",
        "addEntryFn := fun s n => s.insert n",
        "{ exported := #[], server := #[], «private» := decls.qsort Name.quickLt }",
        "declMetaExt.getModuleEntries env idx |>.binSearchContains inferFor Name.quickLt",
    ]:
        if fragment not in meta:
            raise ValueError("private executable meta closure schema drift: " + fragment)
    module = "Lean.Compiler.MetaAttr"
    for variable, prefix in [("metaExt", "META"), ("declMetaExt", "DECL_META")]:
        compiled = re.findall(
            r"^LEAN_EXPORT lean_object\* l___private_Lean_Compiler_MetaAttr_(\d+)__Lean_(" + variable + r");$",
            sources["stage0/stdlib/Lean/Compiler/MetaAttr.c"], re.M)
        if len(compiled) != 1:
            raise ValueError("compiled private meta extension identity drift: " + variable)
        index, identifier = compiled[0]
        lines += [
            f'pub const {prefix}_EXTENSION_MODULE: &str = "{module}";',
            f'pub const {prefix}_EXTENSION_DECLARATION: &str = "Lean.{identifier}";',
            f'pub const {prefix}_EXTENSION_PRIVATE_INDEX: u64 = {int(index)};',
        ]

    # `InstanceEntry.keys : Array InstanceKey` is the pin's DiscrTree path
    # (`abbrev InstanceKey := DiscrTree.Key`). A constructor without fields is a
    # boxed scalar carrying its constructor index; every other one is a heap
    # constructor with that tag and one object field per argument. `FVarId` is a
    # one-field structure, so the runtime stores its `Name` in place.
    if not re.search(r"^abbrev InstanceKey := DiscrTree\.Key\s*$", text[files[1]], re.M):
        raise ValueError("instance key type drift")
    types = text[files[10]]
    if not re.search(r"^namespace Lean\.Meta\s*$", types, re.M) or not re.search(r"^namespace DiscrTree\s*$", types, re.M):
        raise ValueError("namespace moved: Lean.Meta.DiscrTree")
    key = re.findall(r"^\s*\|\s+(\w+)\s*:\s*(.+?)\s*$", declaration(types, "inductive", "Key"), re.M)
    expected = [("star", "Key"), ("other", "Key"), ("lit", "Literal → Key"), ("fvar", "FVarId → Nat → Key"),
                ("const", "Name → Nat → Key"), ("arrow", "Key"), ("proj", "Name → Nat → Nat → Key")]
    if key != expected:
        raise ValueError(f"unsupported DiscrTree.Key inventory: {key}")
    fvar = [line.strip() for line in declaration(text[files[11]], "structure", "FVarId").splitlines() if line.strip()]
    if fvar[:1] != ["name : Name"] or any(not line.startswith("deriving ") for line in fvar[1:]):
        raise ValueError(f"FVarId layout drift: {fvar}")
    literal = re.findall(r"^\s*\|\s+(\w+)\s*\((\w+)\s*:\s*(\w+)\)\s*$", declaration(text[files[11]], "inductive", "Literal"), re.M)
    if literal != [("natVal", "val", "Nat"), ("strVal", "val", "String")]:
        raise ValueError(f"unsupported Literal inventory: {literal}")
    for index, (tag, signature) in enumerate(key):
        arguments = signature.split(" → ")[:-1]
        if any(argument not in {"Literal", "FVarId", "Name", "Nat"} for argument in arguments):
            raise ValueError(f"unsupported DiscrTree.Key field in {tag}")
        lines.append(f"pub const KEY_{tag.upper()}: u8 = {index};")
        if arguments:
            lines.append(f"pub const KEY_{tag.upper()}_POINTERS: usize = {len(arguments)};")
    # Reducibility status (bead fln-gkhu): `reducibilityCore` entries are
    # `Name × ReducibilityStatus`, a `Prod` whose second field is the boxed
    # constructor index of a four-constructor enumeration, in declaration order.
    reducibility = text[files[12]]
    if not re.search(r"^namespace Lean\b", reducibility, re.M):
        raise ValueError("namespace moved: Lean (ReducibilityAttrs)")
    order = re.search(r"^inductive ReducibilityStatus where\s*\n\s*((?:\|\s*\w+\s*)+)", reducibility, re.M)
    if order is None:
        raise ValueError("ReducibilityStatus moved")
    statuses = re.findall(r"\|\s*(\w+)", order.group(1))
    if statuses != [
        "reducible",
        "semireducible",
        "irreducible",
        "implicitReducible",
        "instanceReducible",
    ]:
        raise ValueError(f"ReducibilityStatus constructor drift: {statuses}")
    if not re.search(r"builtin_initialize\s+reducibilityCoreExt\s*:\s*PersistentEnvExtension\s+\(Name × ReducibilityStatus\)\s+\(Name × ReducibilityStatus\)", reducibility):
        raise ValueError("extension schema moved: reducibilityCoreExt")
    if not re.search(r"name\s*:=\s*`reducibilityCore\s*$", reducibility, re.M):
        raise ValueError("reducibilityCore extension name drift")
    lines.append('pub const REDUCIBILITY_EXTENSION: &str = "reducibilityCore";')
    if not re.search(r"builtin_initialize\s+reducibilityExtraExt\s*:\s*SimpleScopedEnvExtension\s+\(Name × ReducibilityStatus\)\s+\(SMap Name ReducibilityStatus\)", reducibility):
        raise ValueError("extension schema moved: reducibilityExtraExt")
    if not re.search(r"name\s*:=\s*`reducibilityExtra\s*$", reducibility, re.M):
        raise ValueError("reducibilityExtra extension name drift")
    lines.append('pub const REDUCIBILITY_EXTRA_EXTENSION: &str = "reducibilityExtra";')
    for index, status in enumerate(statuses):
        constant = re.sub(r"(?<!^)([A-Z])", r"_\1", status).upper()
        lines.append(f"pub const REDUCIBILITY_{constant}: usize = {index};")
    # A parametric attribute exports (declaration, parameter). ExternAttrData
    # is a one-field structure, represented directly by List ExternEntry.
    # The entry enum itself is already generated by gen_ir_contract.py.
    attributes = text[files[3]]
    parametric = declaration(attributes, "structure", "ParametricAttribute")
    if not re.search(r"ext\s*:\s*PersistentEnvExtension \(Name × α\) \(Name × α\)", parametric):
        raise ValueError("parametric attribute entry layout drift")
    register_ext = declaration(attributes, "def", "registerParametricAttributeExt")
    if not re.search(r"name\s*:=\s*ref", register_ext):
        raise ValueError("parametric attribute extension name drift")
    register = declaration(attributes, "def", "registerParametricAttribute (impl")
    if not re.search(r"registerParametricAttributeExt\s*\(α\s*:=\s*α\)\s*impl\.ref", register):
        raise ValueError("parametric attribute extension name drift")
    extern = text[files[13]]
    if not re.search(r"^namespace Lean\b", extern, re.M):
        raise ValueError("namespace moved: Lean (ExternAttr)")
    if not re.search(r"builtin_initialize externAttr : ParametricAttribute ExternAttrData ←\s*registerParametricAttribute", extern):
        raise ValueError("extern attribute registration drift")
    fields = [line.strip() for line in declaration(extern, "structure", "ExternAttrData").splitlines() if line.strip()]
    if fields != ["entries  : List ExternEntry", "deriving Inhabited, BEq, Hashable"]:
        raise ValueError(f"ExternAttrData transparent layout drift: {fields}")
    lines.append('pub const EXTERN_EXTENSION: &str = "Lean.externAttr";')
    # implemented_by is the same parametric-attribute contract with a Name
    # parameter: Prod(declaration, implementation), using the extracted Prod
    # fields above. The extension identity is the registration's declaration,
    # not the surface attribute spelling `implemented_by`.
    implemented_by = text[files[14]]
    if not re.search(r"^namespace Lean\.Compiler\b", implemented_by, re.M):
        raise ValueError("namespace moved: Lean.Compiler (ImplementedByAttr)")
    if not re.search(r"builtin_initialize implementedByAttr : ParametricAttribute Name ←\s*registerParametricAttribute", implemented_by):
        raise ValueError("implemented_by attribute registration drift")
    if not re.search(r"name\s*:=\s*`implemented_by\s*$", implemented_by, re.M):
        raise ValueError("implemented_by attribute name drift")
    lines.append('pub const IMPLEMENTED_BY_EXTENSION: &str = "Lean.Compiler.implementedByAttr";')
    csimp = text["src/Lean/Compiler/CSimpAttr.lean"]
    if not re.search(r"^namespace Lean\.Compiler\s+namespace CSimp\b", csimp, re.M):
        raise ValueError("namespace moved: Lean.Compiler.CSimp (CSimpAttr)")
    if not re.search(
        r"builtin_initialize ext\s*:\s*SimpleScopedEnvExtension Entry State ←\s*"
        r"registerSimpleScopedEnvExtension\b",
        csimp,
    ):
        raise ValueError("csimp extension registration drift")
    if not re.search(r"name\s*:=\s*`csimp\s*$", csimp, re.M):
        raise ValueError("csimp attribute name drift")
    lines.append('pub const CSIMP_EXTENSION: &str = "Lean.Compiler.CSimp.ext";')
    # Inlining attributes (`macro_inline` evaluates arguments lazily): `inlineAttrs`
    # is an `EnumAttributes InlineAttributeKind`, whose extension is named by the
    # registration's declaration and exports `Name × α`, the extracted Prod above,
    # with the kind as the boxed constructor index of a five-constructor enumeration.
    enum = declaration(attributes, "def", "registerEnumAttributes")
    if not re.search(r"ext\s*:\s*PersistentEnvExtension \(Name × α\) \(Name × α\) \(NameMap α\)", enum):
        raise ValueError("enum attribute entry layout drift")
    if not re.search(r"name\s*:=\s*ref\s*$", enum, re.M):
        raise ValueError("enum attribute extension name drift")
    inline = text["src/Lean/Compiler/InlineAttrs.lean"]
    if not re.search(r"^namespace Lean\.Compiler\b", inline, re.M):
        raise ValueError("namespace moved: Lean.Compiler (InlineAttrs)")
    order = re.search(r"^inductive InlineAttributeKind where\s*\n\s*((?:\|\s*\w+\s*)+)", inline, re.M)
    if order is None:
        raise ValueError("InlineAttributeKind moved")
    kinds = re.findall(r"\|\s*(\w+)", order.group(1))
    if kinds != ["inline", "noinline", "macroInline", "inlineIfReduce", "alwaysInline"]:
        raise ValueError(f"InlineAttributeKind constructor drift: {kinds}")
    if not re.search(r"builtin_initialize inlineAttrs : EnumAttributes InlineAttributeKind ←\s*registerEnumAttributes", inline):
        raise ValueError("inline attribute registration drift")
    lines.append('pub const INLINE_EXTENSION: &str = "Lean.Compiler.inlineAttrs";')
    for index, kind in enumerate(kinds):
        constant = re.sub(r"(?<!^)([A-Z])", r"_\1", kind).upper()
        lines.append(f"pub const INLINE_{constant}: usize = {index};")
    # `@[deprecated]` is the same parametric-attribute contract with a
    # `DeprecationEntry` parameter (its layout above): Prod(declaration, entry),
    # identified by the registration's declaration `Lean.Linter.deprecatedAttr`.
    deprecated = text["src/Lean/Linter/Deprecated.lean"]
    if not re.search(r"^namespace Lean\.Linter\b", deprecated, re.M):
        raise ValueError("namespace moved: Lean.Linter (Deprecated)")
    if not re.search(
        r"builtin_initialize deprecatedAttr : ParametricAttribute DeprecationEntry ←\s*"
        r"let ext ← registerParametricAttributeExt \(α := DeprecationEntry\) `Lean\.Linter\.deprecatedAttr\s*"
        r"\(preserveOrder := false\)\s*"
        r"registerParametricAttributeForExt \(ext := ext\) \{\s*\n\s*name := `deprecated\s*$",
        deprecated,
        re.M,
    ):
        raise ValueError("deprecated attribute registration drift")
    if re.search(r"\bref\s*:=", declaration(deprecated, "builtin_initialize", "deprecatedAttr")):
        raise ValueError("deprecated attribute persistence identity drift")
    lines.append('pub const DEPRECATED_EXTENSION: &str = "Lean.Linter.deprecatedAttr";')
    syntax = text["src/Lean/Elab/DeprecatedSyntax.lean"]
    if not re.search(
        r"^namespace Lean\.Elab\s+structure SyntaxDeprecationEntry where\n(?:[ \t].*\n|\n)*"
        r"builtin_initialize deprecatedSyntaxExt\s*:\s*"
        r"SimplePersistentEnvExtension SyntaxDeprecationEntry \(NameMap SyntaxDeprecationEntry\) ←\s*"
        r"registerSimplePersistentEnvExtension \{\s*"
        r"addImportedFn := mkStateFromImportedEntries \(fun m e => m.insert e.kind e\) \{\}\s*"
        r"addEntryFn := fun m e => m.insert e.kind e\s*\}\s*$", syntax, re.M
    ):
        raise ValueError("deprecated syntax registration drift")
    lines.append('pub const DEPRECATED_SYNTAX_EXTENSION: &str = "Lean.Elab.deprecatedSyntaxExt";')
    # Every `DeprecationEntry` field is an `Option`: `none` is a boxed scalar
    # carrying its constructor index, `some` a constructor with one object field.
    option = re.findall(r"^\s*\|\s*(\w+)\s*(.*?)\s*$", declaration(text[files[7]], "inductive", "Option"), re.M)
    if option != [("none", ": Option α"), ("some", "(val : α) : Option α")]:
        raise ValueError(f"Option layout drift: {option}")
    lines += ["pub const OPTION_NONE: usize = 0;", "pub const OPTION_SOME: u8 = 1;",
              "pub const OPTION_SOME_VAL: usize = 0;", "pub const OPTION_SOME_POINTERS: usize = 1;"]
    list_body = declaration(text[files[7]], "inductive", "List")
    constructors = re.findall(r"^\s*\|\s*(\w+)\s*(.*?)\s*$", list_body, re.M)
    if constructors != [("nil", ": List α"), ("cons", "(head : α) (tail : List α) : List α")]:
        raise ValueError(f"List layout drift: {constructors}")
    for index, (tag, _) in enumerate(constructors):
        lines.append(f"pub const LIST_{tag.upper()}: u8 = {index};")
    lines += ["pub const LIST_CONS_HEAD: usize = 0;", "pub const LIST_CONS_TAIL: usize = 1;",
              "pub const LIST_CONS_POINTERS: usize = 2;"]
    lines.extend(parser_contract(text))
    lines.extend(parser_attribute_contract(text))
    lines.extend(grind_contract(text, sources))
    lines.extend(original_const_kind_contract(text, sources))
    lines.extend(matcher_contract(text, sources))
    lines.extend(exported_axioms_contract(text, sources))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    expected = render()
    if args.check:
        if not OUTPUT.exists() or OUTPUT.read_text(encoding="utf-8") != expected:
            raise SystemExit("source extension contract drift; regenerate and review")
    else:
        OUTPUT.write_text(expected, encoding="utf-8")
    print("source extension contract: extracted layouts and extension identities checked")


if __name__ == "__main__":
    main()
