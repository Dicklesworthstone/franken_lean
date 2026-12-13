#!/usr/bin/env -S python3 -I -S
"""Extract the macro runtime's constructor layouts from the exact pinned Lean.

The generated constants are consumed by the native VM methods and the Syntax
conversion boundary. This is an oracle-only build tool, never a product path.
"""

import argparse
import hashlib
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "crates/fln-olean/fixtures/ir/MacroLayoutModule.lean"
OUTPUT = ROOT / "crates/fln-rt/src/syntax_abi_generated.rs"

CONSTRUCTORS = {
    "SOURCE_ORIGINAL": "Lean.SourceInfo.original",
    "SOURCE_SYNTHETIC": "Lean.SourceInfo.synthetic",
    "SYNTAX_NODE": "Lean.Syntax.node",
    "SYNTAX_ATOM": "Lean.Syntax.atom",
    "SYNTAX_IDENT": "Lean.Syntax.ident",
    "SYNTAX_RANGE": "Lean.Syntax.Range.mk",
    "SUBSTRING_RAW": "Substring.Raw.mk",
    "PRERESOLVED_NAMESPACE": "Lean.Syntax.Preresolved.namespace",
    "PRERESOLVED_DECL": "Lean.Syntax.Preresolved.decl",
    "MACRO_CONTEXT": "Lean.Macro.Context.mk",
    "MACRO_STATE": "_private.Init.Prelude.0.Lean.Macro.State.mk",
    "RESULT_OK": "EStateM.Result.ok",
    "RESULT_ERROR": "EStateM.Result.error",
    "EXCEPTION_ERROR": "Lean.Macro.Exception.error",
    "LIST_CONS": "List.cons",
    "PROD": "Prod.mk",
    "NAME_NUM_CTOR": "Lean.Name.num._impl",
}
SCALARS = {
    "SOURCE_NONE_TAG": "Lean.SourceInfo.none",
    "SYNTAX_MISSING_TAG": "Lean.Syntax.missing",
    "EXCEPTION_UNSUPPORTED_TAG": "Lean.Macro.Exception.unsupportedSyntax",
    "LIST_NIL_TAG": "List.nil",
}
FUNCTIONS = {
    "NAME_MK_STR1": "nameMkStr1",
    "NAME_STR": "nameStr",
    "NAME_NUM": "nameNum",
    "LEVEL_SUCC": "levelSucc",
    "LEVEL_MAX": "levelMax",
    "LEVEL_IMAX": "levelIMax",
    "LEVEL_PARAM": "levelParam",
    "LEVEL_MVAR": "levelMVar",
    "EXPR_BVAR": "exprBVar",
    "EXPR_FVAR": "exprFVar",
    "EXPR_MVAR": "exprMVar",
    "EXPR_SORT": "exprSort",
    "EXPR_CONST": "exprConst",
    "EXPR_APP": "exprApp",
    "EXPR_LAM": "exprLam",
    "EXPR_FORALL": "exprForall",
    "EXPR_LET": "exprLet",
    "EXPR_LIT": "exprLit",
    "EXPR_MDATA": "exprMData",
    "EXPR_PROJ": "exprProj",
    "NAME_HAS_MACRO_SCOPES": "nameHasMacroScopes",
    "NAME_ERASE_MACRO_SCOPES": "nameEraseMacroScopes",
    "ADD_MACRO_SCOPE": "addMacroScope",
    "MACRO_ADD_MACRO_SCOPE": "macroAddMacroScope",
    "SYNTAX_IS_OF_KIND": "syntaxIsOfKind",
    "SYNTAX_GET_ARG": "syntaxGetArg",
    "SYNTAX_GET_NUM_ARGS": "syntaxGetNumArgs",
    "SYNTAX_IS_NODE_OF": "syntaxIsNodeOf",
    "SYNTAX_MATCHES_NULL": "syntaxMatchesNull",
    "SYNTAX_MATCHES_IDENT": "syntaxMatchesIdent",
    "SYNTAX_MATCHES_LIT": "syntaxMatchesLit",
    "SYNTAX_GET_OPTIONAL": "syntaxGetOptional",
    "SYNTAX_MK_LIT": "syntaxMkLit",
    "SYNTAX_MK_STR_LIT": "syntaxMkStrLit",
    "SYNTAX_IS_LIT": "syntaxIsLit",
    "SYNTAX_IS_STR_LIT": "syntaxIsStrLit",
    "TSYNTAX_GET_STRING": "tSyntaxGetString",
    "SYNTAX_MK_CHAR_LIT": "syntaxMkCharLit",
    "SYNTAX_IS_CHAR_LIT": "syntaxIsCharLit",
    "TSYNTAX_GET_CHAR": "tSyntaxGetChar",
    "SYNTAX_MK_NUM_LIT": "syntaxMkNumLit",
    "SYNTAX_MK_NAT_LIT": "syntaxMkNatLit",
    "SYNTAX_IS_NAT_LIT": "syntaxIsNatLit",
    "TSYNTAX_GET_NAT": "tSyntaxGetNat",
    "NAT_REPR_FAST": "natReprFast",
    "STRING_TO_LIST_IMPL": "stringToList",
    "SYNTAX_GET_KIND": "syntaxGetKind",
    "SYNTAX_SET_KIND": "syntaxSetKind",
    "SYNTAX_GET_ARGS": "syntaxGetArgs",
    "SYNTAX_GET_SEP_ARGS": "syntaxGetSepArgs",
    "MK_SEP_ARRAY": "mkSepArray",
    "SYNTAX_MK_SEP": "syntaxMkSep",
    "SEP_ARRAY_GET_ELEMS": "sepArrayGetElems",
    "TSEP_ARRAY_GET_ELEMS": "tSepArrayGetElems",
    "SEP_ARRAY_OF_ELEMS": "sepArrayOfElems",
    "TSEP_ARRAY_PUSH": "tSepArrayPush",
    "SYNTAX_SET_ARGS": "syntaxSetArgs",
    "SYNTAX_SET_ARG": "syntaxSetArg",
    "SYNTAX_IS_ATOM": "syntaxIsAtom",
    "SYNTAX_GET_ATOM_VAL": "syntaxGetAtomVal",
    "SYNTAX_SET_ATOM_VAL": "syntaxSetAtomVal",
    "SYNTAX_GET_HEAD_INFO": "syntaxGetHeadInfo",
    "SYNTAX_GET_INFO": "syntaxGetInfo",
    "SYNTAX_GET_HEAD_INFO_OPTIONAL": "syntaxGetHeadInfoOptional",
    "SYNTAX_GET_RANGE": "syntaxGetRange",
    "SYNTAX_HAS_MISSING": "syntaxHasMissing",
    "SYNTAX_REPRINT": "syntaxReprint",
    "SOURCE_INFO_GET_POS": "sourceInfoGetPos",
    "SOURCE_INFO_GET_TAIL_POS": "sourceInfoGetTailPos",
    "SYNTAX_GET_POS": "syntaxGetPos",
    "SYNTAX_GET_TAIL_POS": "syntaxGetTailPos",
    "SOURCE_INFO_FROM_REF": "sourceInfoFromRef",
    "MK_ATOM": "mkAtom",
    "MK_ATOM_FROM": "mkAtomFrom",
    "MK_IDENT": "mkIdent",
    "MK_IDENT_FROM": "mkIdentFrom",
    "MK_CIDENT": "mkCIdent",
    "MK_CIDENT_FROM": "mkCIdentFrom",
    "REPLACE_REF": "replaceRef",
    "MACRO_THROW_ERROR": "macroThrowError",
    "MACRO_THROW_ERROR_AT": "macroThrowErrorAt",
    "MACRO_THROW_UNSUPPORTED": "macroThrowUnsupported",
    "SYNTAX_SET_INFO": "syntaxSetInfo",
    "SYNTAX_IS_MISSING": "syntaxIsMissing",
    "SYNTAX_IS_IDENT": "syntaxIsIdent",
    "SYNTAX_GET_ID": "syntaxGetId",
    "MACRO_GET_CURR_NAMESPACE": "macroGetCurrNamespace",
    "MACRO_HAS_DECL": "macroHasDecl",
    "MACRO_RESOLVE_NAMESPACE": "macroResolveNamespace",
    "MACRO_RESOLVE_GLOBAL_NAME": "macroResolveGlobalName",
}

FORWARDED_FUNCTIONS = {
    "nameNum": "Lean.Name.num._override",
    "levelSucc": "Lean.Level.succ._override",
    "levelMax": "Lean.Level.max._override",
    "levelIMax": "Lean.Level.imax._override",
    "levelParam": "Lean.Level.param._override",
    "levelMVar": "Lean.Level.mvar._override",
    "exprBVar": "Lean.Expr.bvar._override",
    "exprFVar": "Lean.Expr.fvar._override",
    "exprMVar": "Lean.Expr.mvar._override",
    "exprSort": "Lean.Expr.sort._override",
    "exprConst": "Lean.Expr.const._override",
    "exprApp": "Lean.Expr.app._override",
    "exprLam": "Lean.Expr.lam._override",
    "exprForall": "Lean.Expr.forallE._override",
    "exprLet": "Lean.Expr.letE._override",
    "exprLit": "Lean.Expr.lit._override",
    "exprMData": "Lean.Expr.mdata._override",
    "exprProj": "Lean.Expr.proj._override",
    "nameHasMacroScopes": "Lean.Name.hasMacroScopes",
    "nameEraseMacroScopes": "Lean.Name.eraseMacroScopes",
    "syntaxIsNodeOf": "Lean.Syntax.isNodeOf",
    "syntaxMatchesNull": "Lean.Syntax.matchesNull",
    "syntaxMatchesIdent": "Lean.Syntax.matchesIdent",
    "syntaxMatchesLit": "Lean.Syntax.matchesLit",
    "syntaxGetOptional": "Lean.Syntax.getOptional?",
    "syntaxGetSepArgs": "Lean.Syntax.getSepArgs",
    "mkSepArray": "Lean.mkSepArray",
    "syntaxMkSep": "Lean.Syntax.mkSep",
    "sepArrayGetElems": "Lean.Syntax.SepArray.getElems._redArg",
    "tSepArrayGetElems": "Lean.Syntax.TSepArray.getElems._redArg",
    "sepArrayOfElems": "Lean.Syntax.SepArray.ofElems",
    "tSepArrayOfElems": "Lean.Syntax.SepArray.ofElems",
    "tSepArrayPush": "Lean.Syntax.TSepArray.push._redArg",
    "syntaxMkLit": "Lean.Syntax.mkLit",
    "syntaxMkStrLit": "Lean.Syntax.mkStrLit",
    "syntaxIsLit": "Lean.Syntax.isLit?",
    "syntaxIsStrLit": "Lean.Syntax.isStrLit?",
    "tSyntaxGetString": "Lean.TSyntax.getString",
    "syntaxMkCharLit": "Lean.Syntax.mkCharLit",
    "syntaxIsCharLit": "Lean.Syntax.isCharLit?",
    "tSyntaxGetChar": "Lean.TSyntax.getChar",
    "syntaxMkNumLit": "Lean.Syntax.mkNumLit",
    "syntaxMkNatLit": "Lean.Syntax.mkNatLit",
    "syntaxIsNatLit": "Lean.Syntax.isNatLit?",
    "tSyntaxGetNat": "Lean.TSyntax.getNat",
    "natReprFast": "Nat.reprFast",
    "stringToList": "String.toListImpl",
    "syntaxGetInfo": "Lean.Syntax.getInfo?",
    "syntaxGetHeadInfoOptional": "Lean.Syntax.getHeadInfo?",
    "syntaxGetRange": "Lean.Syntax.getRange?",
    "syntaxHasMissing": "Lean.Syntax.hasMissing",
    "syntaxReprint": "Lean.Syntax.reprint",
    "mkIdent": "Lean.mkIdent",
    "mkIdentFrom": "Lean.mkIdentFrom",
    "mkCIdent": "Lean.mkCIdent",
    "mkCIdentFrom": "Lean.mkCIdentFrom",
    "replaceRef": "Lean.replaceRef",
    "macroThrowError": "Lean.Macro.throwError._redArg",
    "macroThrowErrorAt": "Lean.Macro.throwErrorAt._redArg",
    "macroThrowUnsupported": "Lean.Macro.throwUnsupported._redArg",
}


def name_runtime_contract(lean):
    """Read the Name computed-field constructor and hash call signatures.

    The source witness forwards to this override, so its compiler trace does
    not itself contain the constructor allocation or cached-hash store.
    Read that metadata using the existing Reference IR oracle; no imported
    implementation body is granted native execution.
    """
    prefix = subprocess.run([lean, "--print-prefix"], check=True, capture_output=True,
                            text=True, timeout=30).stdout.strip()
    prelude = pathlib.Path(prefix) / "lib/lean/Init/Prelude.ir"
    dumped = subprocess.run(
        [lean, "--run", str(ROOT / "scripts/tribunal/ir_dump.lean"), str(prelude)],
        check=True, capture_output=True, text=True, timeout=120,
    )
    declarations = [line for line in dumped.stdout.splitlines()
                    if line.startswith("(fdecl Lean.Name.num._override ")]
    if len(declarations) != 1:
        raise ValueError("missing or repeated pinned Name.num override")
    declaration = declarations[0]
    constructors = re.findall(
        r"\(vdecl (x\d+) obj \(ctor \(ci Lean\.Name\.num\._impl "
        r"(\d+) (\d+) (\d+) (\d+)\) ([^()]*)\)\)", declaration,
    )
    if len(constructors) != 1:
        raise ValueError("Name.num override is not one reviewed constructor allocation")
    variable, tag, fields, usize_fields, scalar_bytes, arguments = constructors[0]
    if int(usize_fields) != 0 or len(re.findall(r"\bx\d+\b", arguments)) != int(fields):
        raise ValueError("Name.num override has an unexpected object layout")
    stores = re.findall(
        rf"\(sset {re.escape(variable)} (\d+) (\d+) x\d+ (\w+)\)", declaration,
    )
    if stores != [(fields, "0", "u64")] or int(scalar_bytes) != 8:
        raise ValueError("Name.num override does not store exactly one cached UInt64 hash")
    signatures = {}
    for constant, function in [
        ("NAME_HASH", "Lean.Name.hash._override"),
        ("NAME_HASH_BOXED", "Lean.Name.hash._override._boxed"),
    ]:
        declarations = [line for line in dumped.stdout.splitlines()
                        if line.startswith(f"(fdecl {function} ")]
        if len(declarations) != 1:
            raise ValueError(f"missing or repeated pinned {function}")
        signature = re.match(
            rf"\(fdecl {re.escape(function)} \(\(p (x\d+) ([bo]) (\w+)\)\) (\w+) \(body ",
            declarations[0],
        )
        if signature is None:
            raise ValueError(f"unexpected Name hash telescope: {function}")
        parameter, borrowed, parameter_type, result = signature.groups()
        signatures[constant] = (borrowed == "b", parameter_type, result)
        if constant == "NAME_HASH_BOXED":
            body = declarations[0][signature.end() - len("(body "):]
            if re.fullmatch(
                rf"\(body \(vdecl (x\d+) u64 \(fap Lean\.Name\.hash\._override {parameter}\)\) "
                rf"\(dec {parameter} 1 1 0\) \(vdecl (x\d+) obj \(box u64 \1\)\) "
                r"\(ret \2\)\) none\)", body,
            ) is None:
                raise ValueError("Name.hash boxed adapter is not the reviewed direct forwarder")
    if signatures != {
        "NAME_HASH": (True, "tobj", "u64"),
        "NAME_HASH_BOXED": (False, "tobj", "obj"),
    }:
        raise ValueError(f"Name hash signature changed: {signatures}")
    return (int(tag), int(fields), int(scalar_bytes)), signatures


def generate(lean):
    lock = (ROOT / "SUITE.lock").read_text()
    epoch = re.search(r'(?m)^reference leanprover/lean4 .*\bcommit=([0-9a-f]{40})\b', lock)
    if epoch is None:
        raise ValueError("SUITE.lock has no Lean Reference commit")
    pin = epoch.group(1)
    actual = subprocess.run([lean, "--githash"], check=True, capture_output=True, text=True,
                            timeout=30)
    if actual.stdout.strip() != pin:
        raise ValueError(f"Reference commit mismatch: expected {pin}, got {actual.stdout.strip()}")
    compiled = subprocess.run([lean, "-j1", "--stdin"], input=FIXTURE.read_text(),
                              capture_output=True, text=True, timeout=120)
    if compiled.returncode:
        sys.stderr.write(compiled.stdout + compiled.stderr)
        raise ValueError("macro layout fixture did not compile")
    trace = compiled.stdout + compiled.stderr
    # The computed-field constructor is a compiler-emitted override. Bind its
    # native row to the actual forwarded callee, not merely a wrapper whose
    # source-level telescope happens to match.
    name_str = re.search(
        r"(?m)^    def FrankenLean\.MacroLayout\.nameStr \((x_\d+) : tobj\) "
        r"\((x_\d+) : obj\) : tobj :=\n(.*?)(?=^    def |^\[|\Z)", trace, re.S,
    )
    if name_str is None or re.fullmatch(
        rf"\s*let (x_\d+) : tobj := Lean\.Name\.str\._override "
        rf"{re.escape(name_str[1])} {re.escape(name_str[2])};\s*ret \1\s*",
        name_str[3],
    ) is None:
        raise ValueError("Name.str constructor wrapper does not forward the reviewed override")
    # Generic MacroM error helpers compile to reduced-arity runtime functions.
    # Require a direct forwarding body with the same parameter order, so the
    # wrapper's extracted ABI cannot silently describe another callable.
    for wrapper, callee in FORWARDED_FUNCTIONS.items():
        forwarded = re.search(
            rf"(?m)^    def FrankenLean\.MacroLayout\.{wrapper} (.*?) : (\w+) :=\n"
            r"(.*?)(?=^    def |^\[|\Z)", trace, re.S,
        )
        if forwarded is None:
            raise ValueError(f"missing native forwarding wrapper: {wrapper}")
        parameters = re.findall(r"\((x_\d+) : (?:@& )?\w+\)", forwarded[1])
        arguments = " ".join(re.escape(parameter) for parameter in parameters)
        if not parameters or re.fullmatch(
            rf"\s*let (x_\d+) : {re.escape(forwarded[2])} := {re.escape(callee)} "
            rf"{arguments};\s*ret \1\s*", forwarded[3],
        ) is None:
            raise ValueError(f"native wrapper is not the reviewed direct forwarder: {wrapper}")
    layouts = {}
    pattern = r"ctor_(\d+)(?:\.(\d+)\.(\d+))?\[([^\]]+)\]([^;\n]*);"
    for match in re.finditer(pattern, trace):
        tag, usize_fields, scalar_bytes, name, arguments = match.groups()
        if usize_fields not in (None, "0"):
            raise ValueError(f"unexpected usize fields in {name}")
        fields = re.findall(r"\bx_\d+\b|◾", arguments)
        layout = (int(tag), len(fields), int(scalar_bytes or 0))
        previous = layouts.setdefault(name, layout)
        if previous != layout:
            raise ValueError(f"inconsistent layout for {name}: {previous} vs {layout}")
    layouts[CONSTRUCTORS["NAME_NUM_CTOR"]], name_signatures = name_runtime_contract(lean)
    missing = set(CONSTRUCTORS.values()) - layouts.keys()
    if missing:
        raise ValueError(f"missing constructor layouts: {sorted(missing)}")
    scalars = {}
    for constant, name in SCALARS.items():
        tag, fields, scalar = layouts[name]
        if fields or scalar:
            raise ValueError(f"nullary constructor carries fields: {name}")
        scalars[constant] = tag
    lines = [
        "// Generated by scripts/extract/gen_macro_runtime_contract.py; do not edit.",
        f"// Reference commit: {pin}",
        f"// Fixture SHA-256: {hashlib.sha256(FIXTURE.read_bytes()).hexdigest()}",
        "//! Exact constructor layouts used by the native macro runtime.",
        "", "#[derive(Debug, Clone, Copy, PartialEq, Eq)]",
        "pub struct CtorLayout {", "    pub tag: u8,",
        "    pub object_fields: usize,", "    pub scalar_bytes: usize,", "}", "",
    ]
    for constant, name in CONSTRUCTORS.items():
        tag, fields, scalar = layouts[name]
        lines.extend([
            f"/// `{name}`.", f"pub const {constant}: CtorLayout = CtorLayout {{",
            f"    tag: {tag},", f"    object_fields: {fields},",
            f"    scalar_bytes: {scalar},", "};", "",
        ])
    for constant, tag in scalars.items():
        lines.append(f"pub const {constant}: usize = {tag};")
    # Range fields remain arbitrary Nat objects at runtime. Extract their
    # positions from the compiler's getters rather than assuming source order.
    for function, constant in [
        ("syntaxRangeStart", "SYNTAX_RANGE_START_FIELD"),
        ("syntaxRangeStop", "SYNTAX_RANGE_STOP_FIELD"),
    ]:
        getter = re.search(
            rf"(?m)^    def FrankenLean\.MacroLayout\.{function} \((x_\d+) : @& obj\) : tobj :=\n"
            r"(.*?)(?=^    def |^\[|\Z)", trace, re.S,
        )
        if getter is None:
            raise ValueError(f"missing Syntax.Range getter: {function}")
        projection = re.fullmatch(
            rf"\s*let (x_\d+) : tobj := proj\[(\d+)\] {re.escape(getter[1])};\s*inc \1;\s*ret \1\s*", getter[2],
        )
        if projection is None:
            raise ValueError(f"Syntax.Range getter is not one object projection: {function}")
        field = int(projection[2])
        if field >= layouts[CONSTRUCTORS["SYNTAX_RANGE"]][1]:
            raise ValueError(f"Syntax.Range getter is outside the extracted layout: {function}")
        lines.extend(["", f"pub const {constant}: usize = {field};"])
    # Derive positional fields from the pin's compiled pattern projections.
    # SourceInfo positions are erased Nat values, not host-width integers.
    for function, constant, constructor in [
        ("sourceOriginalPos", "SOURCE_ORIGINAL_POS_FIELD", "SOURCE_ORIGINAL"),
        ("sourceOriginalTailPos", "SOURCE_ORIGINAL_TAIL_POS_FIELD", "SOURCE_ORIGINAL"),
        ("sourceSyntheticPos", "SOURCE_SYNTHETIC_POS_FIELD", "SOURCE_SYNTHETIC"),
        ("sourceSyntheticTailPos", "SOURCE_SYNTHETIC_TAIL_POS_FIELD", "SOURCE_SYNTHETIC"),
    ]:
        getter = re.search(
            rf"(?m)^    def FrankenLean\.MacroLayout\.{function} \((x_\d+) : @& tobj\) : tobj :=\n"
            r"(.*?)(?=^    def |^\[|\Z)", trace, re.S,
        )
        if getter is None:
            raise ValueError(f"missing SourceInfo getter: {function}")
        projection = re.fullmatch(
            rf"\s*case {re.escape(getter[1])} : tobj of\s*"
            rf"{re.escape(CONSTRUCTORS[constructor])} →\s*"
            rf"let (x_\d+) : tobj := proj\[(\d+)\] {re.escape(getter[1])};\s*inc \1;\s*ret \1\s*"
            r"default →\s*let (x_\d+) : tagged := 0;\s*ret \3\s*", getter[2],
        )
        if projection is None:
            raise ValueError(f"SourceInfo getter is not the reviewed projection: {function}")
        field = int(projection[2])
        if field >= layouts[CONSTRUCTORS[constructor]][1]:
            raise ValueError(f"SourceInfo getter is outside the extracted layout: {function}")
        lines.extend(["", f"pub const {constant}: usize = {field};"])
    for function, constant in [
        ("sourceOriginalLeading", "SOURCE_ORIGINAL_LEADING_FIELD"),
        ("sourceOriginalTrailing", "SOURCE_ORIGINAL_TRAILING_FIELD"),
    ]:
        getter = re.search(
            rf"(?m)^    def FrankenLean\.MacroLayout\.{function} \((x_\d+) : @& tobj\) : obj :=\n"
            r"(.*?)(?=^    def |^\[|\Z)", trace, re.S,
        )
        if getter is None:
            raise ValueError(f"missing SourceInfo trivia getter: {function}")
        projection = re.fullmatch(
            rf"\s*case {re.escape(getter[1])} : tobj of\s*Lean\.SourceInfo\.original →\s*"
            rf"let (x_\d+) : obj := proj\[(\d+)\] {re.escape(getter[1])};\s*inc \1;\s*ret \1\s*"
            r"default →\s*let (x_\d+) : obj := FrankenLean\.MacroLayout\.\w+\._closed_\d+;\s*inc \3;\s*ret \3\s*",
            getter[2],
        )
        if projection is None:
            raise ValueError(f"SourceInfo trivia getter is not the reviewed projection: {function}")
        field = int(projection[2])
        if field >= layouts[CONSTRUCTORS["SOURCE_ORIGINAL"]][1]:
            raise ValueError(f"SourceInfo trivia getter is outside the extracted layout: {function}")
        lines.extend(["", f"pub const {constant}: usize = {field};"])
    canonical = re.search(
        r"(?m)^    def FrankenLean\.MacroLayout\.sourceSyntheticCanonical \((x_\d+) : @& tobj\) : u8 :=\n"
        r"(.*?)(?=^    def |^\[|\Z)", trace, re.S,
    )
    if canonical is None:
        raise ValueError("missing SourceInfo canonical getter")
    projection = re.fullmatch(
        rf"\s*case {re.escape(canonical[1])} : tobj of\s*Lean\.SourceInfo\.synthetic →\s*"
        rf"let (x_\d+) : u8 := sproj\[(\d+), (\d+)\] {re.escape(canonical[1])};\s*ret \1\s*"
        r"default →\s*let (x_\d+) : u8 := 0;\s*ret \4\s*", canonical[2],
    )
    if projection is None:
        raise ValueError("SourceInfo canonical getter is not the reviewed scalar projection")
    objects, offset = int(projection[2]), int(projection[3])
    _, fields, scalar_bytes = layouts[CONSTRUCTORS["SOURCE_SYNTHETIC"]]
    if objects != fields or offset >= scalar_bytes:
        raise ValueError("SourceInfo canonical flag is outside the extracted layout")
    lines.extend([
        "", f"pub const SOURCE_SYNTHETIC_CANONICAL_OBJECT_FIELDS: usize = {objects};",
        f"pub const SOURCE_SYNTHETIC_CANONICAL_BYTE_OFFSET: usize = {offset};",
    ])
    # The confinement boundary must not hand-copy the opaque field's offset.
    # Require the exact getter emitted by the pin, not an arbitrary projection
    # elsewhere in the trace or a fallback to a remembered source field order.
    for function, constant, rust_type in [
        ("contextMethods", "MACRO_CONTEXT_METHODS_FIELD", "u64"),
        ("contextQuotation", "MACRO_CONTEXT_QUOTATION_FIELD", "usize"),
        ("contextScope", "MACRO_CONTEXT_SCOPE_FIELD", "usize"),
    ]:
        getter = re.search(
            rf"(?m)^    def FrankenLean\.MacroLayout\.{function} \((x_\d+) : @& obj\) : tobj :=\n"
            r"(.*?)(?=^    def |^\[|\Z)", trace, re.S,
        )
        if getter is None:
            raise ValueError(f"missing Macro.Context getter: {function}")
        projection = re.fullmatch(
            rf"\s*let (x_\d+) : tobj := proj\[(\d+)\] {re.escape(getter[1])};\s*inc \1;\s*ret \1\s*", getter[2],
        )
        if projection is None:
            raise ValueError(f"Macro.Context getter is not one object projection: {function}")
        field = int(projection[2])
        if field >= layouts[CONSTRUCTORS["MACRO_CONTEXT"]][1]:
            raise ValueError(f"Macro.Context getter is outside the extracted layout: {function}")
        lines.extend(["", f"pub const {constant}: {rust_type} = {field};"])
    for constant, function in FUNCTIONS.items():
        signature = re.search(
            rf"(?m)^    def FrankenLean\.MacroLayout\.{function} (.*?) : (\w+) :=$", trace,
        )
        if signature is None:
            raise ValueError(f"missing primitive signature: {function}")
        parameters, result = signature.groups()
        matches = re.findall(r"\(x_\d+ : (@& )?(\w+)\)", parameters)
        if not matches:
            raise ValueError(f"missing primitive parameters: {function}")
        borrowed = ", ".join("true" if borrow else "false" for borrow, _ in matches)
        types = ", ".join(f'"{type_}"' for _, type_ in matches)
        lines.extend([
            "", f"pub const {constant}_BORROWED: &[bool] = &[{borrowed}];",
            f"pub const {constant}_PARAMETERS: &[&str] = &[{types}];",
            f'pub const {constant}_RESULT: &str = "{result}";',
        ])
    for constant, (borrowed, parameter, result) in name_signatures.items():
        lines.extend([
            "", f"pub const {constant}_BORROWED: &[bool] = &[{str(borrowed).lower()}];",
            f'pub const {constant}_PARAMETERS: &[&str] = &["{parameter}"];',
            f'pub const {constant}_RESULT: &str = "{result}";',
        ])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, help="Exact pinned Reference executable")
    parser.add_argument("--check", action="store_true", help="Compare without writing")
    parser.add_argument("--output", type=pathlib.Path, default=OUTPUT)
    args = parser.parse_args()
    try:
        generated = generate(args.lean)
        if args.check:
            if args.output.read_text() != generated:
                raise ValueError(f"macro runtime contract drift: {args.output}")
        else:
            args.output.write_text(generated)
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
