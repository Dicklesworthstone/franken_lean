//! Standalone zero-CC static native binary emitter for `--backend iron`
//! (plan §11.3, §17.3, Gate G6; bead `fln-rc1218-bridge-program-gtxv.33`).
//!
//! Emits complete, directly executable Linux ELF64 binaries (`x86_64` and
//! `aarch64`) and macOS Mach-O 64-bit relocatable object containers (`arm64`)
//! with **ZERO system C compiler, linker, or libc dependency** (D1/D2).
//!
//! For `IronTarget::X86_64Linux`, the emitted ELF64 binary contains a complete
//! `_start` runtime stub that invokes the compiled FLBC entry function, untags
//! the returned small `Nat`, formats it in decimal ASCII on the stack, writes
//! `<decimal>\n` to stdout via Linux `sys_write(1, ...)`, and exits with code 0
//! via `sys_exit_group(0)` (or exits with code 86 if `IRON_DEOPT_SENTINEL` fired).

use crate::{CompiledStencilImage, IronError, IronTarget};

const ELF_BASE_VADDR: u64 = 0x0040_0000;
const ELF_HEADER_BYTES: usize = 64;
const ELF_PHDR_BYTES: usize = 56;
const ELF_CODE_OFFSET: usize = 0x1000;

/// Emit a standalone static native executable (ELF64 on Linux, Mach-O 64-bit
/// object container on macOS arm64) from a compiled stencil image.
pub(crate) fn emit_native_container(image: &CompiledStencilImage) -> Result<Vec<u8>, IronError> {
    match image.target {
        IronTarget::X86_64Linux => Ok(emit_x86_64_linux_elf(image)),
        IronTarget::AArch64Linux => Ok(emit_aarch64_linux_elf(image)),
        IronTarget::AArch64Darwin => Ok(emit_aarch64_darwin_macho(image)),
    }
}

/// Emit a complete runnable Linux x86-64 ELF64 executable (`PT_LOAD` RX at
/// `0x400000`, `_start` at `0x401000`, compiled stencils immediately after).
fn emit_x86_64_linux_elf(image: &CompiledStencilImage) -> Vec<u8> {
    // Build `_start` runtime stub:
    //   call entry_fn
    //   test rax, rax
    //   jz deopt_exit (exit_group(86))
    //   shr rax, 1                  ; untag small Nat
    //   sub rsp, 32                 ; decimal digit buffer [rsp..rsp+32]
    //   lea rsi, [rsp + 31]         ; cursor at end
    //   mov byte ptr [rsi], 0x0a    ; '\n'
    //   mov r8d, 1                  ; length = 1
    //   mov ecx, 10                 ; divisor = 10
    // .digit_loop:
    //   xor edx, edx
    //   div rcx                     ; rax = q, rdx = rem
    //   add dl, '0'
    //   dec rsi
    //   mov byte ptr [rsi], dl
    //   inc r8
    //   test rax, rax
    //   jnz .digit_loop
    //   ; sys_write(1, rsi, r8)
    //   mov eax, 1
    //   mov edi, 1
    //   mov rdx, r8
    //   syscall
    //   ; sys_exit_group(0)
    //   mov eax, 231
    //   xor edi, edi
    //   syscall
    // .deopt_exit:
    //   mov eax, 231
    //   mov edi, 86
    //   syscall
    let mut start_stub: Vec<u8> = Vec::with_capacity(128);
    // call rel32 (patched once we know aligned offset of compiled code)
    start_stub.push(0xe8);
    let call_patch_off = start_stub.len();
    start_stub.extend_from_slice(&0i32.to_le_bytes());
    // test rax, rax; jz rel8 .deopt_exit
    start_stub.extend_from_slice(&[0x48, 0x85, 0xc0, 0x74]);
    let deopt_patch_off = start_stub.len();
    start_stub.push(0u8);
    // shr rax, 1; sub rsp, 32; lea rsi, [rsp+31]; mov byte [rsi], 10; mov r8d, 1; mov ecx, 10
    start_stub.extend_from_slice(&[
        0x48, 0xd1, 0xe8, // shr rax, 1
        0x48, 0x83, 0xec, 0x20, // sub rsp, 32
        0x48, 0x8d, 0x74, 0x24, 0x1f, // lea rsi, [rsp + 31]
        0xc6, 0x06, 0x0a, // mov byte ptr [rsi], '\n'
        0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, // mov r8d, 1
        0xb9, 0x0a, 0x00, 0x00, 0x00, // mov ecx, 10
    ]);
    let loop_top = start_stub.len();
    start_stub.extend_from_slice(&[
        0x31, 0xd2, // xor edx, edx
        0x48, 0xf7, 0xf1, // div rcx
        0x80, 0xc2, 0x30, // add dl, '0'
        0x48, 0xff, 0xce, // dec rsi
        0x88, 0x16, // mov byte ptr [rsi], dl
        0x49, 0xff, 0xc0, // inc r8
        0x48, 0x85, 0xc0, // test rax, rax
    ]);
    // jnz loop_top
    let jnz_next = start_stub.len() + 2;
    let rel_loop = (loop_top as isize) - (jnz_next as isize);
    start_stub.push(0x75);
    start_stub.push((rel_loop as i8) as u8);
    // sys_write(1, rsi, r8) + sys_exit_group(0)
    start_stub.extend_from_slice(&[
        0xb8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1 (SYS_write)
        0xbf, 0x01, 0x00, 0x00, 0x00, // mov edi, 1 (stdout)
        0x4c, 0x89, 0xc2, // mov rdx, r8
        0x0f, 0x05, // syscall
        0xb8, 0xe7, 0x00, 0x00, 0x00, // mov eax, 231 (SYS_exit_group)
        0x31, 0xff, // xor edi, edi
        0x0f, 0x05, // syscall
    ]);
    let deopt_target = start_stub.len();
    let rel_deopt = (deopt_target as isize) - ((deopt_patch_off + 1) as isize);
    start_stub[deopt_patch_off] = (rel_deopt as i8) as u8;
    // .deopt_exit: sys_exit_group(86)
    start_stub.extend_from_slice(&[
        0xb8, 0xe7, 0x00, 0x00, 0x00, // mov eax, 231
        0xbf, 0x56, 0x00, 0x00, 0x00, // mov edi, 86
        0x0f, 0x05, // syscall
    ]);
    while !start_stub.len().is_multiple_of(16) {
        start_stub.push(0x90);
    }
    let entry_target = start_stub.len() + image.entry_offset;
    let call_rel = (entry_target as isize) - ((call_patch_off + 4) as isize);
    start_stub[call_patch_off..call_patch_off + 4]
        .copy_from_slice(&(call_rel as i32).to_le_bytes());

    let mut payload = Vec::with_capacity(start_stub.len() + image.code.len());
    payload.extend_from_slice(&start_stub);
    payload.extend_from_slice(&image.code);

    build_elf64_image(0x3e, &payload) // EM_X86_64 = 62 (0x3e)
}

fn emit_aarch64_linux_elf(image: &CompiledStencilImage) -> Vec<u8> {
    // Minimal AArch64 `_start`: bl entry; mov x8, #94 (SYS_exit_group); lsr x0, x0, #1; svc #0
    let mut payload = Vec::with_capacity(16 + image.code.len());
    let delta_insns = ((16 + image.entry_offset) / 4) as u32;
    let bl = 0x9400_0000 | (delta_insns & 0x03ff_ffff);
    payload.extend_from_slice(&bl.to_le_bytes());
    payload.extend_from_slice(&0xd341_fc00u32.to_le_bytes()); // lsr x0, x0, #1
    payload.extend_from_slice(&0xd280_0bc8u32.to_le_bytes()); // mov x8, #94
    payload.extend_from_slice(&0xd400_0001u32.to_le_bytes()); // svc #0
    payload.extend_from_slice(&image.code);
    build_elf64_image(0xb7, &payload) // EM_AARCH64 = 183 (0xb7)
}

fn build_elf64_image(e_machine: u16, code_payload: &[u8]) -> Vec<u8> {
    let total_size = ELF_CODE_OFFSET + code_payload.len();
    let mut elf = vec![0u8; total_size];
    let entry_vaddr = ELF_BASE_VADDR + (ELF_CODE_OFFSET as u64);

    // ELF64 Header (64 bytes)
    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[7] = 0; // ELFOSABI_NONE
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&entry_vaddr.to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&(ELF_HEADER_BYTES as u64).to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&(ELF_HEADER_BYTES as u16).to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&(ELF_PHDR_BYTES as u16).to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum = 1

    // Single PT_LOAD RX Program Header (56 bytes at offset 64)
    let ph = ELF_HEADER_BYTES;
    elf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X (strict W^X!)
    elf[ph + 8..ph + 16].copy_from_slice(&0u64.to_le_bytes()); // p_offset
    elf[ph + 16..ph + 24].copy_from_slice(&ELF_BASE_VADDR.to_le_bytes()); // p_vaddr
    elf[ph + 24..ph + 32].copy_from_slice(&ELF_BASE_VADDR.to_le_bytes()); // p_paddr
    elf[ph + 32..ph + 40].copy_from_slice(&(total_size as u64).to_le_bytes()); // p_filesz
    elf[ph + 40..ph + 48].copy_from_slice(&(total_size as u64).to_le_bytes()); // p_memsz
    elf[ph + 48..ph + 56].copy_from_slice(&0x1000u64.to_le_bytes()); // p_align

    elf[ELF_CODE_OFFSET..].copy_from_slice(code_payload);
    elf
}

/// Emit a valid 64-bit little-endian ARM64 Mach-O relocatable object
/// (`MH_MAGIC_64`, `CPU_TYPE_ARM64`, `MH_OBJECT`, single `LC_SEGMENT_64`
/// containing `__TEXT,__text` with the compiled AArch64 stencils).
fn emit_aarch64_darwin_macho(image: &CompiledStencilImage) -> Vec<u8> {
    let header_size = 32usize;
    let seg_cmd_size = 72usize + 80usize; // segment_command_64 + 1 section_64
    let code_off = (header_size + seg_cmd_size).div_ceil(16) * 16;
    let total = code_off + image.code.len();
    let mut out = vec![0u8; total];

    // mach_header_64
    out[0..4].copy_from_slice(&0xfeed_facfu32.to_le_bytes()); // MH_MAGIC_64
    out[4..8].copy_from_slice(&0x0100_000cu32.to_le_bytes()); // CPU_TYPE_ARM64
    out[8..12].copy_from_slice(&0u32.to_le_bytes()); // CPU_SUBTYPE_ARM64_ALL
    out[12..16].copy_from_slice(&1u32.to_le_bytes()); // MH_OBJECT
    out[16..20].copy_from_slice(&1u32.to_le_bytes()); // ncmds = 1
    out[20..24].copy_from_slice(&(seg_cmd_size as u32).to_le_bytes()); // sizeofcmds
    out[24..28].copy_from_slice(&0u32.to_le_bytes()); // flags

    // LC_SEGMENT_64 (0x19)
    let sc = header_size;
    out[sc..sc + 4].copy_from_slice(&0x19u32.to_le_bytes());
    out[sc + 4..sc + 8].copy_from_slice(&(seg_cmd_size as u32).to_le_bytes());
    out[sc + 8..sc + 14].copy_from_slice(b"__TEXT");
    out[sc + 32..sc + 40].copy_from_slice(&(image.code.len() as u64).to_le_bytes()); // vmsize
    out[sc + 40..sc + 48].copy_from_slice(&(code_off as u64).to_le_bytes()); // fileoff
    out[sc + 48..sc + 56].copy_from_slice(&(image.code.len() as u64).to_le_bytes()); // filesize
    out[sc + 56..sc + 60].copy_from_slice(&5u32.to_le_bytes()); // maxprot = R|X
    out[sc + 60..sc + 64].copy_from_slice(&5u32.to_le_bytes()); // initprot = R|X
    out[sc + 64..sc + 68].copy_from_slice(&1u32.to_le_bytes()); // nsects = 1

    // section_64 (__TEXT, __text)
    let s = sc + 72;
    out[s..s + 6].copy_from_slice(b"__text");
    out[s + 16..s + 22].copy_from_slice(b"__TEXT");
    out[s + 40..s + 48].copy_from_slice(&(image.code.len() as u64).to_le_bytes()); // size
    out[s + 48..s + 52].copy_from_slice(&(code_off as u32).to_le_bytes()); // offset
    out[s + 52..s + 56].copy_from_slice(&2u32.to_le_bytes()); // align = 2^2 = 4
    out[s + 64..s + 68].copy_from_slice(&0x8000_0400u32.to_le_bytes()); // PURE_INSTRUCTIONS | SOME_INSTRUCTIONS

    out[code_off..].copy_from_slice(&image.code);
    out
}
