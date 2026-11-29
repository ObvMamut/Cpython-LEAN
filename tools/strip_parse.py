"""tools/strip_parse.py: c/ without the parsing core, as PRs 1 to 3 send it (D-39).

    python3 tools/strip_parse.py OUTDIR [SRCDIR]   the four files of SRCDIR (default c/),
                                                   stripped, into OUTDIR

c/ holds the core in its final state, PR 4's parsing included: section 13 of uscale.c
(uscale_strtod_digits, uscale_strtod_trunc) and their declarations in uscale.h. PRs 1 to 3 come before PR 4, so they
send c/ without those. This removes them, each piece found exactly once or the script stops;
a core with none of them (an older candidate in SRCDIR) passes through unchanged:
- uscale.c: everything from section 13's heading to the end of the file;
- uscale.h: the <stdint.h> include, the _Py_ renames and the declarations with their comments.
uscale_mul.h and uscale_pow10.h are copied unchanged.

tools/cpython_uscale.sh builds modes 0, 023 and pr3 from this output, and modes pr4 from c/
itself; tools/pr2.sh sends it as PR 2's core; tools/pr1_core.py starts from it.

Test tooling, not the implementation: no Lean twin.
"""

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
C = ROOT / "c"

SECTION = "\n\n/* ---- 13. Parsing ("
H_PIECES = [
    "#include <stdint.h>\n",
    "#define uscale_strtod_digits _Py_uscale_strtod_digits\n",
    "#define uscale_strtod_trunc _Py_uscale_strtod_trunc\n",
    "/* Parsing, for _Py_dg_strtod:",
]
H_END = "int uscale_strtod_trunc(uint64_t d, int p, uint64_t *bits);\n\n"


def die(msg):
    sys.exit(f"strip_parse: {msg}")


def has_parse(c_text, h_text):
    """Whether the core has the parsing pieces: all of them, or none, else it stops."""
    found = [SECTION in c_text] + [piece in h_text for piece in H_PIECES]
    if any(found) and not all(found):
        die("the core has some of the parsing pieces but not all")
    return all(found)


def strip_c(text):
    if text.count(SECTION) != 1:
        die("section 13's heading is not in uscale.c exactly once")
    return text[: text.index(SECTION)].rstrip("\n") + "\n"


def strip_h(text):
    for piece in H_PIECES[:-1]:
        if text.count(piece) != 1:
            die(f"{piece.strip()!r} is not in uscale.h exactly once")
        text = text.replace(piece, "")
    first = H_PIECES[-1]
    if text.count(first) != 1 or text.count(H_END) != 1:
        die("the parsing declarations are not in uscale.h exactly once")
    i, j = text.index(first), text.index(H_END) + len(H_END)
    if i > j:
        die("the declaration's comment comes after it in uscale.h")
    return text[:i] + text[j:]


def main():
    if len(sys.argv) not in (2, 3):
        die("usage: python3 tools/strip_parse.py OUTDIR [SRCDIR]")
    out = pathlib.Path(sys.argv[1])
    src = pathlib.Path(sys.argv[2]) if len(sys.argv) == 3 else C
    out.mkdir(parents=True, exist_ok=True)
    texts = {f: (src / f).read_text()
             for f in ("uscale.c", "uscale.h", "uscale_mul.h", "uscale_pow10.h")}
    if has_parse(texts["uscale.c"], texts["uscale.h"]):
        texts["uscale.c"] = strip_c(texts["uscale.c"])
        texts["uscale.h"] = strip_h(texts["uscale.h"])
    for name, text in texts.items():
        path = out / name
        # Unchanged files keep their timestamps, so make rebuilds only what changed.
        if not path.exists() or path.read_text() != text:
            with open(path, "w", newline="\n") as f:   # LF on every platform
                f.write(text)


if __name__ == "__main__":
    main()
