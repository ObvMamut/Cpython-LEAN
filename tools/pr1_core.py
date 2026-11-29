"""Cut the mode 0 core for PR 1 out of c/ (docs/PR1_DRAFT.md).

    python3 tools/pr1_core.py OUTDIR

writes OUTDIR/uscale.c, uscale.h, uscale_mul.h and uscale_pow10.h, the files
PR 1 adds to CPython's Python/. PR 1 routes mode 0 only, so it carries only
the code mode 0 runs:
- uscale.c is sections 1 to 8 of c/uscale.c, less section 2 and the three
  other helpers that only modes 2 and 3 call, renumbered, with the comments
  that mention those modes reworded;
- uscale.h is c/uscale.h less uscale_dtoa_fixed and its buffer size, and
  less PR 4's parsing declaration (tools/strip_parse.py);
- uscale_mul.h is copied with its first lines naming the repository;
- uscale_pow10.h is copied unchanged (the table is generated from Lean and
  never edited, CLAUDE.md).

The code itself is not edited: every function the output keeps is
byte-for-byte the one in c/uscale.c, which the differential tests and the
Lean twin check run. Every edit below must match exactly once, and the
output must not mention the code it leaves out, so the script fails loudly
when c/ drifts instead of producing a stale cut.
"""
import pathlib
import re
import shutil
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from strip_parse import strip_h  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
C = ROOT / "c"
REPO = "https://github.com/ObvMamut/Cpython-LEAN"

CUT = "/* ---- 9. Modes 2 and 3"

# Section 2, the fields of a pattern (exp_field, frac_field, mant, expo), is
# used only by modes 2 and 3: unpack64 reads the bits itself. It is removed
# from its heading to the next one.
DROP_SECTION = ("/* ---- 2. The fields of a binary64 pattern", "/* ---- 3. ")

# The other static functions in sections 1 to 8 that only modes 2 and 3
# call. Each is removed with the comment block just above it.
UNUSED = ["to_nat", "u_div", "pow10_u64"]

C_EDITS = [
    (
        """/* c/uscale.c: the digits of _Py_dg_dtoa in modes 0, 2 and 3, from Russ Cox's
 * uscale algorithm (docs/ARCHITECTURE.md, "The three paths").
 *
 *   mode 0      uscale_dtoa_short: Short, the shortest round-trip digits
 *   modes 2, 3  uscale_dtoa_fixed. Mode 2: FixedWidth up to 18 digits, the
 *               exact path with fixed-size integers beyond. Mode 3: one
 *               uscale call when its shift is in range, the exact path
 *               otherwise, with no decimal exponent
 *
 * Written from the Lean definitions, not from Go's or the Ruby PR's code
 * (D-04): lean/Uscale/Twins.lean and the files it imports.""",
        f"""/* Python/uscale.c: the digits of _Py_dg_dtoa in mode 0, repr(float), from
 * Russ Cox's uscale algorithm ("Floating-Point Printing and Parsing Can Be
 * Simple And Fast", 2026).
 *
 *   mode 0      uscale_dtoa_short: Short, the shortest round-trip digits
 *
 * The Lean definitions and proofs named below are in
 * {REPO}, and file names such as
 * lean/Uscale/Twins.lean and docs/ARCHITECTURE.md are relative to it.
 *
 * Written from the Lean definitions, not from Go's or Ruby's code:
 * lean/Uscale/Twins.lean and the files it imports.""",
    ),
    (
        """ * Where the C must differ from its twin, its comment says so. Three kinds
 * of difference recur:""",
        """ * Where the C must differ from its twin, its comment says so. Two kinds of
 * difference recur:""",
    ),
    (
        """ *   calls floor_div_pow2.
 * - Big integers. The exact path's naturals are arrays of 32-bit limbs on
 *   the stack, with a capacity check that the 2560-bit bound
 *   (Uscale.exact_calls_fit) says never fails.
""",
        """ *   calls floor_div_pow2.
""",
    ),
    (
        """/* binary64 is 64 bits wide, and int is 32 bits: the exponent arithmetic
   below is sized for it, and dtoa.c's ndigits clamp INT_MAX - 1024 is then
   Uscale.clampNdigits's 2^31 - 1 - 1024. A C89 form of the checks, since
   MSVC compiles CPython without /std:c11, and _Static_assert needs it. */""",
        """/* binary64 is 64 bits wide, and int is 32 bits: the exponent arithmetic
   below is sized for it. A C89 form of the checks, since MSVC compiles
   CPython without /std:c11, and _Static_assert needs it. */""",
    ),
    (
        """ * -308 <= p <= 341, the table's range, for every p that Short and
 * FixedWidth make (Uscale.short_shiftOk_normal, _skewed, _subnormal,
 * Uscale.fixed_shiftOk), and mode 3 calls it only for -309 <= p <= 341 with
 * 1 <= s <= 63, which rules out -309 (dtoa_mode3), so p is in the table. */""",
        """ * -308 <= p <= 341, the table's range, for every p that Short makes
 * (Uscale.short_shiftOk_normal, _skewed, _subnormal), so p is in the
 * table. */""",
    ),
    (
        """ *   <x * 2^e * 10^p>; the shiftOk checks there give 1 <= s <= 63 for every
 *   e and p that Short and FixedWidth use, and mode 3 tests 1 <= s <= 63
 *   itself before it calls uscale (Uscale.dtoa_mode3_fast).""",
        """ *   <x * 2^e * 10^p>; the shiftOk checks there give 1 <= s <= 63 for every
 *   e and p that Short uses.""",
    ),
    (
        """ *   zeros, and Uscale.trim_zeros_twice for fixed_path. The first cut is
 *   trim_step's test for n = 1. */""",
        """ *   zeros. The first cut is trim_step's test for n = 1. */""",
    ),
]

MUL_EDITS = [
    (
        """/* c/uscale_mul.h: the 64 x 64 -> 128-bit multiply behind one interface
 * (docs/ARCHITECTURE.md, "The 64 x 128 multiply").""",
        f"""/* Python/uscale_mul.h: the 64 x 64 -> 128-bit multiply behind one
 * interface. File names below are relative to
 * {REPO}.""",
    ),
]

H_EDITS = [
    (
        """/* c/uscale.h: the interface _Py_dg_dtoa's router calls (docs/ARCHITECTURE.md).
 *
 * Plain C11, with no Python headers, so that the harness and the tests can
 * build c/uscale.c on its own. In CPython the files sit in Python/ and only
 * Python/dtoa.c calls them, inside its #if _PY_SHORT_FLOAT_REPR == 1 block
 * (docs/SPEC.md, "The _PY_SHORT_FLOAT_REPR gate"). */""",
        f"""/* Python/uscale.h: the interface _Py_dg_dtoa calls in mode 0.
 *
 * Plain C11, with no Python headers, so that uscale.c builds on its own.
 * Only Python/dtoa.c calls it, inside its #if _PY_SHORT_FLOAT_REPR == 1
 * block. The Lean definitions and proofs named below are in
 * {REPO}, and file names such as
 * docs/SPEC.md are relative to it. */""",
    ),
    ("#include <stddef.h>\n\n", ""),
    (
        "#define uscale_dtoa_fixed _Py_uscale_dtoa_fixed\n",
        "",
    ),
]

# Blocks of uscale.h removed whole: from the first line to the last, both
# included, and the blank line after.
H_BLOCKS = [
    ("/* Modes 2 and 3 return at most 767 digits", "#define USCALE_FIXED_BUFSIZE 768"),
    ("/* Modes 2 and 3, for the positive", "                      size_t bufsize, int *decpt);"),
]

# Nothing in the output may name what PR 1 leaves out.
FORBIDDEN = re.compile(
    r"fixed|mode 2|mode 3|modes 2|exact_|exact path|Router23\.lean\)\.|"
    r"clamp|D-\d\d|\bc/uscale|to_nat|u_div|\bmant\(|\bexpo\(",
    re.IGNORECASE,
)
# The one Lean file name that contains "Router23" and stays: dtoa_digits's
# twin and its theorem live there.
ALLOWED = ["Uscale.dtoa_digits (lean/Uscale/Router23.lean)",
           "Uscale.encodes_digits (lean/Uscale/Router23.lean)"]


def die(msg):
    sys.exit(f"pr1_core: {msg}")


def edit(text, old, new, what):
    n = text.count(old)
    if n != 1:
        die(f"{what}: expected one match, found {n}:\n{old}")
    return text.replace(old, new)


def drop_function(text, name):
    # The comment block just above the definition, the return type line,
    # "name(" at column 0, and everything up to the closing brace at column 0.
    pat = re.compile(
        r"\n/\* Lean twin:(?:(?!\*/).)*\*/\n[^\n]+\n" + re.escape(name)
        + r"\([^\n]*\)\n\{\n.*?\n\}\n",
        re.DOTALL,
    )
    found = pat.findall(text)
    if len(found) != 1:
        die(f"function {name}: expected one definition, found {len(found)}")
    return pat.sub("\n", text, count=1)


def drop_block(text, first, last):
    i = text.find(first)
    j = text.find(last, i)
    if i < 0 or j < 0 or text.count(first) != 1:
        die(f"header block {first!r} not found exactly once")
    j += len(last)
    if text[j:j + 2] != "\n\n":
        die(f"header block {first!r} is not followed by a blank line")
    return text[:i] + text[j + 2:]


def functions(text):
    """Each function as {name: its return type line through its closing
    brace}: PEP 7 puts the name at column 0 and the braces alone on a line."""
    pat = re.compile(r"^([^\n]+)\n([a-z_0-9]+)\((.*?)^\}$", re.M | re.S)
    return {m.group(2): m.group(0) for m in pat.finditer(text)}


def check_same_code(cut, src):
    have, want = functions(cut), functions(src)
    if not have:
        die("no functions found in the cut; the PEP 7 pattern is stale")
    for name, body in have.items():
        if want.get(name) != body:
            die(f"function {name} differs from c/uscale.c")
    return len(have)


def check_clean(name, text):
    long = [i + 1 for i, line in enumerate(text.splitlines()) if len(line) > 79]
    if long:
        die(f"{name}: lines over 79 characters (PEP 7): {long}")
    for allowed in ALLOWED:
        text = text.replace(allowed, "")
    bad = [line for line in text.splitlines() if FORBIDDEN.search(line)]
    if bad:
        die(f"{name} still mentions code PR 1 leaves out:\n" + "\n".join(bad))


def main():
    if len(sys.argv) != 2:
        die("usage: python3 tools/pr1_core.py OUTDIR")
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)

    src = (C / "uscale.c").read_text()
    if src.count(CUT) != 1:
        die(f"the section marker {CUT!r} is not in c/uscale.c exactly once")
    text = src[: src.index(CUT)].rstrip("\n") + "\n"
    for old, new in C_EDITS:
        text = edit(text, old, new, "uscale.c")
    first, nxt = DROP_SECTION
    if text.count(first) != 1 or text.count(nxt) != 1:
        die(f"section {first!r} or {nxt!r} not found exactly once")
    text = text[: text.index(first)] + text[text.index(nxt):]
    for name in UNUSED:
        text = drop_function(text, name)
    # Renumber the section headings 1, 2, ... in order; one-digit numbers
    # keep each heading's width.
    count = iter(range(1, 100))
    text = re.sub(r"^/\* ---- \d+\. ",
                  lambda m: f"/* ---- {next(count)}. ", text, flags=re.M)
    text = re.sub(r"\n{4,}", "\n\n\n", text)
    check_clean("uscale.c", text)
    nfun = check_same_code(text, src)
    (out / "uscale.c").write_text(text)

    hdr = strip_h((C / "uscale.h").read_text())
    for first, last in H_BLOCKS:
        hdr = drop_block(hdr, first, last)
    for old, new in H_EDITS:
        hdr = edit(hdr, old, new, "uscale.h")
    check_clean("uscale.h", hdr)
    (out / "uscale.h").write_text(hdr)

    mul = (C / "uscale_mul.h").read_text()
    for old, new in MUL_EDITS:
        mul = edit(mul, old, new, "uscale_mul.h")
    (out / "uscale_mul.h").write_text(mul)
    # Generated from Lean: copied byte for byte (CLAUDE.md).
    shutil.copyfile(C / "uscale_pow10.h", out / "uscale_pow10.h")
    print(f"pr1_core: wrote {out}/uscale.c ({text.count(chr(10))} lines,"
          f" {nfun} functions, each as in c/uscale.c), uscale.h,"
          " uscale_mul.h, uscale_pow10.h")


if __name__ == "__main__":
    main()
