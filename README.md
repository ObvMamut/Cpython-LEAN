# uscale for CPython

This project replaces the digit generation core of CPython's `Python/dtoa.c` with Russ Cox's uscale algorithm, written in C11 and proven correct in Lean 4.

> For every finite binary64 value, the shortest printer returns the shortest decimal that round trips, choosing the closest one when several qualify, and the fixed printers return the correctly rounded (ties to even) decimal. All of this is machine checked in Lean against an exact rational model, and the C code matches CPython's current output bit for bit on every test.

**Status, 29 November 2026:** the printers are proven and implemented, and so is parsing for inputs of up to 19 significant digits. Nothing has been sent upstream yet.
- There is a harness that calls CPython's own dtoa.c, and the CPython contract is checked.
- `lean/Uscale/Spec.lean` states what the printers and the parser must do. Claude wrote it, and the owner has not reviewed it yet. Before any proof, its definitions were run against dtoa.c on 79,918 cases, with 0 mismatches.
- **Proven in Lean**, with no `sorry` and without `native_decide`:
  - the uscale scaling step, for every power of ten with |p| ≤ 400: Cox's Theorem 1;
  - Cox's optimized 64-bit uscale, on every input the printers and the parser give it;
  - the shortest printer, the fixed width printer and the exact fallback;
  - end to end: `_Py_dg_dtoa`'s modes 0, 2 and 3, as the word-level Lean twins compute them, meet `Spec.lean` for every 64-bit pattern and every C `int` ndigits (`dtoa_mode0_correct`, `dtoa_mode2_correct`, `dtoa_mode3_correct`);
  - parsing: on a decimal with at most 19 significant digits, the parser's twin returns the correctly rounded double whenever it answers (`parse_digits_correct`), and otherwise leaves the input to Gay's code.
- **The C core**, translated from those twins, with its differential tests. The C itself is not proven, apart from a few leaf functions; see below.
- The table of powers of ten is generated from Lean into `c/uscale_pow10.h`.

## What is proven and what is not

1. **Proven in Lean:**
   - the uscale scaling step;
   - the shortest printer;
   - the fixed width printers;
   - the exact fallback;
   - the parser, for up to 19 significant digits.

   All five are proven as algorithms over integers and rationals.
2. **Not proven:** that the C source implements those algorithms. The C is a line by line translation of the Lean definitions. A shared generated table and differential testing tie the two together. That is evidence, not proof.

   The exception is a few leaf functions. CBMC, a bounded model checker for C, proves for every input that they meet their Lean statements:
   - the portable 64 × 64 → 128-bit multiply, with a Lean lemma for its algebra;
   - the bit field extraction and `unpack64`;
   - `bit_length64` and `floor_div_pow2`.

   It also proves that `digit_string` stays inside its buffers. These are proofs about the C, as CBMC reads C. They cover none of the printers' own logic.
3. **Parsing** (`float(str)`) is limited to inputs with at most 19 significant digits that miss Gay's floating-point fast path, such as the 17 digits `repr` writes. Gay's fast path stays first, since short inputs would gain little. Everything else in `_Py_dg_strtod` stays Gay's code:
   - the syntax and `errno`;
   - the signs of zero;
   - results that round to 0 or to infinity;
   - inputs of 20 or more digits.

## How it works

`_Py_dg_dtoa` becomes a thin router:
- Mode 0 (`repr`) goes to the shortest printer.
- Modes 2 and 3 (`'e'`, `'g'`, `'f'`, `round`) go to the fixed width printer when the answer needs at most 18 digits. Longer answers go to a small exact path.

`_Py_dg_strtod` gets one step after Gay's fast path. An input of at most 19 digits goes to `uscale_strtod_digits`, which returns the double nearest d · 10^e with one 64 × 128-bit multiply, or declines. On a decline, Gay's big-integer code runs as before.

The Lean script that defines the table of powers of ten also writes it out as a C header, so the C table equals the proven one. The header is packed: every 16th entry and a 2-bit correction for each entry. A kernel check proves that the C's way of rebuilding an entry, modelled word by word in Lean, gives the proven entry for all 650 of them, p ∈ [−308, 341], the range the C reads.

The work is planned as four CPython PRs, built from `tools/`:

| PR | What | Built by |
|---|---|---|
| 1 | `repr`, mode 0, through the new core | `tools/pr1.sh` |
| 2 | modes 2 and 3 | `tools/pr2.sh` |
| 3 | Gay's digit generation removed from `dtoa.c` | `tools/dtoa_pr3.patch` |
| 4 | parsing of up to 19 digits | `tools/dtoa_strtod.patch` |

## Speed and size

The pinned CPython (`cb9d78f2`) with all four PRs, against the same commit unpatched. This is `bench/bench_format.py` on one machine, built with GCC 14.2.1 and CPython's default `-O3`, pinned to one core. Each figure is the median of the per-round speedups over 6 alternating rounds, 10,000 values per class:

| Speedup | random bit patterns | financial | scientific | integer |
|---|---|---|---|---|
| `repr(x)` | 6.68× | 3.17× | 1.92× | 4.72× |
| `f"{x:.17g}"` | 3.71× | 2.36× | 1.93× | 2.29× |
| `f"{x:.4f}"` | 6.30× | 1.35× | 1.60× | 1.90× |
| `round(x, 2)` | 4.28× | 1.20× | 1.47× | 2.18× |
| `float(repr(x))` | 2.99× | 1.03× | 1.29× | 1.29× |

In the same `-O3` build, `dtoa.o` + `uscale.o` together are 1,294 bytes bigger than today's `dtoa.o` (28,277 against 26,983 bytes of text). Built as python.org builds it (`--enable-optimizations --with-lto`), the interpreter with PRs 1 to 3 is 2,936 bytes smaller than the baseline.

## Layout and checks

| Folder | What is in it |
|---|---|
| `lean/` | Lake project `Uscale`: the exact model, the word-level twins of the C, and the proofs. `lean/Uscale/Spec.lean` holds the main statements. |
| `c/` | The C core: `uscale.c`, `uscale.h`, `uscale_mul.h`, and `uscale_pow10.h`, which is generated from Lean and never edited by hand. |
| `harness/` | Differential drivers that call Gay's `_Py_dg_dtoa` and `_Py_dg_strtod` from a pinned CPython build. |
| `tests/` | The C against its Lean twins, structured and hard inputs, and Python-level comparisons. |
| `bench/` | Benchmarks. |
| `tools/` | The checks, the table export, the patches to `dtoa.c`, and the scripts that build each PR. |

Every C function names its Lean twin and the theorem that covers it, in a comment above the function.

```sh
export PATH=$HOME/.elan/bin:$PATH   # Lean 4 through elan; the toolchain is pinned in lean/
tools/check.sh                      # build the Lean, check the axioms, regenerate the header
make -C harness cpython             # fetch and build the pinned CPython, once
make -C harness diff                # the C against _Py_dg_dtoa, modes 0, 2 and 3, both multiplies
make -C harness parse               # the C against _Py_dg_strtod, both multiplies
make -C harness twins               # the C against its Lean twins
tools/cpython_uscale.sh test        # CPython with the router; USCALE_MODES=0, 023, pr3 or pr4
tools/cross_check.sh                # 32-bit, big-endian and ARM targets, mostly under QEMU
tools/sanitize_check.sh             # ASan and UBSan
tools/cbmc_check.sh                 # the CBMC proofs
```

## Trust base

- Every main theorem may depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. `tools/check.sh` checks `#print axioms`. It also checks that no `sorry`, `admit`, axiom declaration or `native_decide` remains, and that the header regenerates identically. CI runs it on every push.
- The large powers check and the other range checks run in the Lean kernel through `decide +kernel`. The largest takes 34 s, so `native_decide` is not used and the Lean compiler is not in the trusted base. Parsing adds one such check, of all 746 large table entries, which takes about 10 s.
- rnd₆₄, the IEEE model the statements use, is proven to agree with Lean core's own binary64 model: its bit reading and its `Float.ofScientific` rounding.
- The C is not verified, apart from the leaf functions of item 2. Their CBMC proofs also trust CBMC 6.11.0, its C front end (LP64, as on x86-64) and its SAT solver, CaDiCaL 3.0.0.

## Prior work

| Effort | What it is | Proof |
|---|---|---|
| Russ Cox, uscale | Shortest, fixed width (up to 18 digits) and parse (up to 19 digits), all built on one primitive. Shipped in Go. | Proof by Ivy: Lemmas 1 to 8 are deductive and the large powers are checked by computation. The printers themselves are argued in prose. |
| floatium | Drop-in package that speeds up `repr`, `format` and `float(str)`: 6.11× on `repr` of random bits, 9.86× on `.4f`. Its backends are C++ or patched libraries. | None |
| Ruby Feature #22256 | A uscale-based replacement for Ruby's `missing/dtoa.c`. Open, with a PR. | None |
| FloatSpec (a Lean port of Coq's Flocq), Lean core `Float.Model` | Lean models of IEEE 754. | Not about conversion. FloatSpec still has many `sorry`. |

As far as our searches show, nobody has proven Cox's printers correct in a proof assistant. That proof, of the shortest printer especially, is the new mathematics here.

## Licence and attribution

- **This repository:** no licence chosen yet.
- **Upstream:** code that goes to CPython is contributed under the PSF contributor agreement.
- **Our own C:** written from our Lean definitions.
- **Borrowed code:** anything taken from Go (BSD licence), Cox's reference code or the Ruby PR keeps its licence and attribution.

## AI disclosure

Claude (Anthropic) writes the proofs and the C translation. Since 27 November 2026 it also writes the theorem statements in `lean/Uscale/Spec.lean`, and it works autonomously under rules the owner set. Before anything goes upstream, the owner reviews every line, the statements first, and must be able to explain any line without notes. This disclosure is repeated in every PR description and in the discussion post.

## Sources

1. Russ Cox, *Floating-Point Printing and Parsing Can Be Simple And Fast*, 19 January 2026. <https://research.swtch.com/fp>
2. Russ Cox, *Fast Unrounded Scaling: Proof by Ivy*, 19 January 2026. <https://research.swtch.com/fp-proof>
3. Go source, `internal/strconv/uscale.go`. <https://github.com/golang/go/blob/master/src/internal/strconv/uscale.go>
4. CPython main: `Python/dtoa.c`, `Python/pystrtod.c`, `Objects/floatobject.c`, `Include/internal/pycore_dtoa.h`. <https://github.com/python/cpython>
5. *Faster float to string conversions*, the floatium thread on discuss.python.org (May 2026). *URL to add.*
6. Ruby Feature #22256 <https://bugs.ruby-lang.org/issues/22256> (its PR: <https://github.com/ruby/ruby/pull/18373>), and Ruby Feature #21308 <https://bugs.ruby-lang.org/issues/21308>.
7. CPython devguide, *Guidelines for using AI tools* <https://devguide.python.org/getting-started/ai-tools/>. The triage process post: *URL to add.*
8. bpo message 292048 (21 April 2017), on updating dtoa.c. <https://bugs.python.org/msg292048>
9. Lean reference, *Floating-Point Numbers*. <https://lean-lang.org/doc/reference/latest/Basic-Types/Floating-Point-Numbers/>
