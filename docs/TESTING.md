# Testing

## The oracle

The oracle is Gay's dtoa.c itself, called directly from C through `_Py_dg_dtoa`.
- The aim is zero differing bytes in every mode, across digits, decpt and sign.
- A difference is our bug, unless we can show dtoa.c is the one that is wrong. Then it becomes a separate bug report against CPython, never a silent change.

## Suites

Sizes and schedules are intentions. Adjust them when reality says so.

| Suite | What it covers | Size | When it runs |
|---|---|---|---|
| Differential, random bits | All three modes; uniformly random 64-bit patterns; ndigits from 0 to 20, and negative for mode 3 | 10⁹ per mode | `tools/diff_big.sh`, by hand for now: no NAS job exists |
| Differential, structured | The structured inputs below | about 10⁷ | every commit |
| Lean versus C | Compiled Lean definitions against the C, on the same inputs | 10⁸ | every commit |
| Differential, parsing | `uscale_strtod_digits` against `_Py_dg_strtod` (M7): each double's shortest digits, its 16 to 19 digit roundings and their neighbours, halfway points cut to 16 to 19 digits, random decimals ([parsecheck](#files)) | 2.5 × 10⁸ decimals | `make -C harness parse`, every commit; 10⁷ doubles before PR 4 |
| Fuzzing | A libFuzzer harness comparing new and old, under ASan and UBSan | continuous | a weekly campaign |
| CPython suite | `./python -m test` on the patched interpreter, watching `test_float`, `test_strtod`, `test_format`, `test_fstring` and `test_json` closely | full suite | before every PR push |
| Portability | The forced portable multiply, 32-bit and big-endian targets through QEMU, sanitizers, a free-threaded build, MSVC and Apple clang | the core's `--gen` output against x86_64's, not dtoa.c ([Other platforms](#other-platforms)) | `tools/cross_check.sh`, `tools/sanitize_check.sh`, before each PR; MSVC and macOS on every push, `.github/workflows/platforms.yml` |

The nightly and weekly runs start in the milestone that needs them (M3), not before.

## Structured inputs

- Every power of two.
- Every subnormal boundary.
- All integers below 2⁵³ near powers of ten.
- **The hardest cases, by exact search** (`tools/hard_cases.py`, after Paxson 1991 and Cox's modfirst). For each of the 2,098 binades, they are the doubles closest to a rounding boundary:
  - mode 2 for n = 1 to 18;
  - mode 3 for p from −308 to 323;
  - mode 0's round trip midpoints, both sides, for n = 1 to 17.

  Exact ties are included. That makes 314,547 cases; deciding one needs up to 123 bits of precision. The file is generated, not committed: `python3 -I tools/hard_cases.py > build/hard_cases.txt` takes about 3 s and its output is deterministic. On 27 Nov 2026 the pinned build matched an exact reference on every line, and on a separate 4,000-line sample checked by Claude.
- For mode 3 and `round`:
  - ndigits from −308 to 323;
  - exact ties, such as 0.125 to 2 places;
  - inputs whose result is empty.

## Harness

- `harness/` holds the C drivers. From M3, each one calls both implementations on the same input and compares digits, decpt and sign byte for byte.
- Claude wrote the harness in M0 ([D-10](DECISIONS.md#d-10--2026-11-27--a-lighter-method)).
- It reaches `_Py_dg_dtoa` by linking the pinned CPython build statically ([D-11](DECISIONS.md#d-11--2026-11-27--the-harness-links-a-pinned-cpython-build)).
- Harness code is test code, not the implementation. Rule 4 (Lean twin comments) covers the C under `c/`, not `harness/` or `tools/`.

### Building and running

```sh
make -C harness cpython   # once: fetch the baseline into build/cpython and build it (a few minutes)
make -C harness check     # build the drivers and run the M0 check
build/harness/pycheck --count 100000 --seed 1   # a quicker run with another seed
build/harness/pycheck --probe 0x8000000000000000 0 0 1e-10 3 2   # raw (digits, decpt, sign) for X MODE NDIGITS
build/cpython/python -I tools/tie_cases.py        # the mode 0 tie rule (SPEC_01)

# M3 and M5: the new C
make -C harness mul-test                          # the multiply, native and forced portable paths
make -C harness big-test                          # the exact path's division against a bit-by-bit reference (3 s)
python3 -I tools/hard_cases.py > build/hard_cases.txt   # the hard cases (3 s, deterministic)
make -C harness diff DIFF_ARGS="--cases $PWD/build/hard_cases.txt"   # c/uscale.c vs _Py_dg_dtoa, modes 0, 2, 3, both multiply paths
make -C harness diff DIFF_ARGS="--count 100000000 --subnormals 10000000"   # the big random run
tools/diff_big.sh                                 # the long run: 10^9 patterns, 10^8 subnormals, 12 parallel shards, both multiply paths
make -C harness twins                             # c/uscale.c vs the Lean twins, under the Lean interpreter
tools/cpython_uscale.sh test                      # patched CPython, mode 0 routed (PR 1): the float test subset
USCALE_MODES=023 tools/cpython_uscale.sh fulltest -j16   # modes 0, 2 and 3 routed (PR 2): the whole suite
tools/pr1.sh test                                 # PR 1 as sent: the mode 0 cut of c/, its patch, its build and checks
tools/pr2.sh test                                 # PR 2 as sent, on top of PR 1: the same tree as USCALE_MODES=023
USCALE_DST=$PWD/build/cpython-pr3 USCALE_MODES=pr3 tools/cpython_uscale.sh fulltest -j8   # PR 3's draft: Gay's digit generation removed
make -C harness parse                             # M7: uscale_strtod_digits vs _Py_dg_strtod, both multiply paths (2 s)
make -C harness parse PARSE_ARGS="--count 10000000 --subnormals 1000000"   # the big run (200 s per path)
USCALE_DST=$PWD/build/cpython-pr4 USCALE_MODES=pr4 tools/cpython_uscale.sh fulltest -j8   # PR 4's draft: parsing, on top of PR 3
build/cpython-pr4/python -I tests/py_strtod_diff.py > new.txt   # and the same under build/cpython/python, then cmp
build/cpython/python -I bench/bench_format.py     # timings, one interpreter at a time (bench/compare.py)
```

`build/` is ignored by git. `harness/Makefile` refuses to build against a checkout that is not at the pinned commit.

### Files

| File | Role |
|---|---|
| `harness/oracle.c` | Calls `_Py_dg_dtoa` and `_Py_dg_strtod` the way the callers do, inside the same `_Py_SET_53BIT_PRECISION_*` brackets. M3's differential drivers reuse it. |
| `harness/inputs.c` | A seeded splitmix64 generator of random bit patterns, plus about 21,000 structured inputs, negatives included. The full structured suite is M3's job. |
| `harness/pycheck.c` | The M0 check, described below. |
| `tools/tie_cases.py` | An exact rational check of the mode 0 tie rule ([SPEC_01](SPEC.md#spec_01-mode-0)). |
| `harness/diffcheck.c` | The new C against `_Py_dg_dtoa`, byte for byte, in modes 0, 2 and 3: structured inputs with an ndigits sweep (every `round()` n from −308 to 323, the clamp), boundaries, random patterns, random subnormals, and `--cases` files, each line also negated. A negative return or a malformed result counts as a mismatch. |
| `tests/lean_twin_check.c`, `tools/LeanTwinDump.lean` | The C against the Lean twins, from `unpack64` to the router and the parser (the `Q` cases), through the Lean interpreter ([D-21](DECISIONS.md#d-21--2026-11-27--the-c-core)). |
| `harness/parsecheck.c` | M7's differential: `uscale_strtod_digits` against `_Py_dg_strtod` on decimals made from each input double (its shortest digits; its roundings to 16 to 19 digits, ±1 in the last; the halfway point to the next double, cut to 16 to 19 digits, and the cut + 1; a random decimal near it; a random decimal anywhere). An answer must equal Gay's bits. A decline must be one the contract allows: p outside the table, or a result of 0 or infinity. Any other decline fails the run too, since none should happen: four bugs planted in copies of the C were each caught, one of them only through a decline. |
| `tools/hard_cases.py` | The hardest printing cases for every binade, by exact search. |
| `tests/mul_test.c` | `c/uscale_mul.h` against a reference built from 16-bit pieces. |
| `tests/big_test.c` | The exact path's `big_divmod`, Knuth's Algorithm D, against binary long division ([D-30](DECISIONS.md#d-30--2026-11-28--the-exact-path-divides-a-limb-at-a-time)). Random inputs almost never take its add-back step, so one set is built to take it; with that step removed from a copy of the C, the test fails. The other sets are structured limbs and the exact path's own shapes, m · 2^a · 5^b over 2^c · 5^d. |
| `tests/py_strtod_diff.py` | The bits of `float(s)` for about 500,000 decimal strings by default (hard cases, exact halfway points written out and nudged, random decimals, and since M7 halfway points cut to 16 to 19 digits, which take PR 4's new path), written to a file on each interpreter: PR 3 must leave the parser unchanged, and PR 4 must give the same bits. |
| `tests/py_format_diff.py` | Python-level output, `repr`, `str`, `e`/`f`/`g`/`%` and `round`, written to a file on each interpreter, for a byte comparison of the baseline with the patched build. |
| `tools/cpython_uscale.sh` | Builds the pinned CPython with the router patches applied, then runs its tests. `USCALE_DST` and `USCALE_CONFIGURE` keep other configurations in their own trees. |
| `tools/diff_big.sh` | The long differential run: diffcheck in parallel shards with consecutive seeds, on both multiply paths. |
| `tools/strip_parse.py` | `c/` less PR 4's parsing: uscale.c's section 13 and its declaration in uscale.h. PRs 1 to 3 come before PR 4, so `cpython_uscale.sh` builds every mode but `pr4` from it, and `pr1_core.py`, `pr2.sh` and CI's patched build start from it. |
| `tools/pr1_core.py`, `tools/pr1.sh`, `tools/pr2.sh` | PR 1 and PR 2 as they would be sent. The script cuts the mode 0 code out of `c/` and fails if any function it keeps differs from `c/uscale.c`, or if the cut still mentions modes 2 and 3. `pr1.sh test` builds the patch and compares Python-level output with the baseline. `pr2.sh test` checks that PR 1 + PR 2 give exactly the tree `USCALE_MODES=023` builds and tests. |

### The M0 check

For every input, `pycheck` calls `_Py_dg_dtoa` directly and compares the result with Python's own output, which it gets in process through the C API:

| Python | dtoa call | Precisions |
|---|---|---|
| `repr(x)` | mode 0 | none |
| `format(x, '.{p}e')` | mode 2, ndigits p + 1 | 0–20, then 21 to 770 |
| `format(x, '.{p}g')` | mode 2, ndigits max(p, 1) | 0–20, then 21 to 770 |
| `format(x, '.{p}f')` | mode 3, ndigits p | 0–20, then 21 to 1,100 |
| `round(x, n)` | mode 3, then `_Py_dg_strtod` of the string `double_round` builds; the OverflowError condition is compared too | −308 to 323 |

- **Structured inputs** get every precision listed, and every n for `round`.
- **Each random input** gets:
  - repr;
  - one random precision each for `e`, `g` and `f`, biased towards the digits that matter;
  - one random n for `round`.
- **The shape row** checks that dtoa never returns a leading zero, nor a trailing zero other than `"0"` itself.

**The limitation.** Python's text is parsed back into (sign, digits, decpt). This cannot see the trailing zeros that dtoa strips, nor decpt for an empty mode 3 result. `--probe` shows those raw, and [SPEC.md](SPEC.md) records them.

**Detection.** A check that cannot fail proves nothing. So three deliberately broken copies of `pycheck` were run on 27 Nov 2026, with 2,000 random inputs plus the structured set. All three were caught:

| Broken copy | Mismatches |
|---|---|
| ndigits p instead of p + 1 for `e` | 395,353 |
| the sign dropped in the `round` string | 6,754,467 |
| the NaN sign no longer ignored | 392 |

The M0 aim was that the harness reproduces Python's own output (`repr`, `format`, `round`) on about 10⁶ inputs in all three modes. This shows that calling `_Py_dg_dtoa` directly sees exactly what Python prints. The result is in [STATUS.md](STATUS.md).

## Portability

- **The portable multiply.** Force it on with the macro ([ARCHITECTURE.md](ARCHITECTURE.md#the-64--128-multiply)), and run the full differential suite.
- **A 32-bit build**, for example `-m32` on x86.
- **Big endian**, through QEMU user mode.
- **MSVC (`_umul128`, `__umulh`).** There is no local machine for these paths. GitHub's Windows runners build them ([Other platforms](#other-platforms)).

## Other platforms

The C core on other targets, under sanitizers, and in a free-threaded CPython. Claude added these on 28 Nov 2026.

```sh
tools/cross_check.sh      # 7 targets x 2 multiply paths: lean_twin_check --gen against x86_64's, and mul_test
tools/sanitize_check.sh   # lean_twin_check under ASan + UBSan; diffcheck and parsecheck under UBSan, and ASan + UBSan
USCALE_DST=$PWD/build/cpython-ft USCALE_CONFIGURE=--disable-gil USCALE_MODES=023 tools/cpython_uscale.sh test
build/cpython-ft/python -I -X gil=0 tests/ft_stress.py   # 16 threads format the same floats, against one thread
```

- **The method.** `lean_twin_check --gen` writes each case with the core's answer, and needs only libc. The x86_64 output (gcc, `unsigned __int128`) is the reference, and the Lean twins agree with it on every case of the three runs. Every other build must reproduce it byte for byte, with the default multiply and with `USCALE_PORTABLE_MUL`, for three runs: the default, `--count 400000 --seed 7` and `--count 4000000 --seed 11`. Each run covers all fifteen kinds of case.
- **The targets.** i386 and armhf, 32-bit little endian, where the default is the portable multiply. powerpc, 32-bit big endian. aarch64, 64-bit little endian, with gcc and with Lean's clang. s390x and ppc64, 64-bit big endian.
- **How.** Nothing is installed on the host. The compilers run in throwaway Debian containers (`docker run --rm`, no privileges): Debian's cross gcc 12 builds static binaries, and the host's `qemu-*` runs them in user mode. i386 is built by the i386 Debian image's own gcc and runs natively. Lean's clang has no s390x or ppc backend, so it builds only the aarch64 one. The host's gcc has no sanitizer runtimes, so the sanitized builds run in debian:trixie, whose gcc 14 and glibc 2.41 match the host's, so the pinned static libpython links.
- **Not covered locally.** MSVC and macOS: only CI reaches them (below). dtoa.c itself on the QEMU targets: diffcheck needs a libpython for the target, so there only the core runs, against x86_64's answers.
- **MSVC and macOS, in CI.** `.github/workflows/platforms.yml` runs on GitHub's runners: with MSVC, Windows x64 (`_umul128`), ARM64 (`__umulh`, on `windows-11-arm`) and x86 (the portable multiply); with Apple clang, macOS arm64. Claude added it on 28 Nov 2026. The first run, on 28 Nov 2026, passed on all eight jobs ([run](https://github.com/ObvMamut/Cpython-LEAN/actions/runs/46139336901)). Every `--gen` run matched, mul_test found 0 mismatches in 100,001,089 cases per path, and the subset passed (15/15). The Python-level output was identical to the baseline's, with the same hashes on every platform as on Linux. There were no warnings in the uscale files and no new ones in dtoa.c.
  - *core*: lean_twin_check and mul_test, built by `cl /std:c11` or by `cc` with the flags above, with the default multiply and with `USCALE_PORTABLE_MUL`. The three `--gen` runs above must match `tests/gen_reference.sha256`, the hashes of x86_64's output with LF line endings. mul_test must find no mismatch and name the multiply the job is for.
  - *cpython*: the pinned CPython, fetched shallow, is built twice: as it is, and with `c/` and both router patches, the tree of `USCALE_MODES=023`. Windows uses `PCbuild\build.bat -e --no-ssl --no-tkinter -c Release`, macOS `./configure && make`. The patched build runs the float test subset of `tools/cpython_uscale.sh`. `tests/py_format_diff.py` and `tests/py_strtod_diff.py` must write the same bytes on both builds, and the patched build may have no warning in the uscale files and no new one in dtoa.c.
  - Windows needs a few externals after all. `pcbuild.proj` builds `_decimal`, which needs mpdecimal, and `_ctypes` and `_ctypes_test`, which need libffi, even under `-E`. That was read from PCbuild at the pinned commit, not tried. OpenSSL and Tcl/Tk are left out, since no test in the subset needs them. On macOS, `_decimal` builds only where libmpdec is installed; otherwise test_decimal skips its C half.
- **Found on the way.** lean_twin_check drew three kinds of case with two generator calls in one expression. C leaves their order unspecified, and gcc -O1 with ASan picked the other order, so it generated other cases. The calls are now sequenced, in the order that gave the reference, so the reference did not change.

## CBMC

```sh
tools/cbmc_check.sh              # every check, about 2 minutes
tools/cbmc_check.sh mul fields   # only those
```

CBMC proves properties of a few leaf functions for every input ([D-38](DECISIONS.md#d-38--2026-11-28--cbmc-proves-the-cs-leaf-functions-for-every-input)). Claude added it on 28 Nov 2026.
- **The harness.** `tests/cbmc_check.c` includes `c/uscale.c` whole, so its static functions are visible. Each `check_NAME` draws its inputs as nondet values and asserts, in C, what Lean states of the function's twin. The file lists the checks and the Lean statement behind each.
- **What else is proven.** Every check also proves, on the code it reaches, that:
  - there are no out-of-bounds accesses or bad pointers;
  - there is no signed overflow, out-of-range shift or lossy conversion;
  - every `assert` holds;
  - with `--unwinding-assertions`, that the loops stop within their bounds.

  Unsigned wraparound is an error too, in the checks where none is meant.
- **The control.** `check_control` claims something false about `bit_length64`, and the script requires it to fail first. That shows the assertions are live: under `-DNDEBUG`, for instance, they would vanish, and every check would pass.
- **CBMC itself.** The script uses `$CBMC`, else `cbmc` on PATH, else `nix build nixpkgs#cbmc` from the public binary cache. It was written against CBMC 6.11.0, which solves with CaDiCaL 3.0.0. Logs go to `build/cbmc/`. CI does not run it.

## Benchmarks

- Use pyperf microbenchmarks on the same input classes that floatium published: random bits, financial, scientific, and integer valued. That keeps the numbers comparable.
- Time `repr(x)`, `f"{x:.4f}"` and `round(x, 2)`, before and after.
- Run on x86-64, and on ARM if a machine can be borrowed.
- Report code size, in lines of C and in object file bytes, against dtoa.c's 2,855 lines at the baseline (recounted in M0).
- Lead the writeup with formatting. Parsing changes only in PR 4's draft (M7), and `bench_format.py`'s `float(repr)` row times it: `float(s)` on the strings `repr(x)` writes.
- **The core alone** (`bench/core_bench.c`, M6, D-28). `bench_format.py` times whole Python operations, where the digit code is a part of the cost, and a change of a few percent in it is lost in the noise. `make -C harness bench` builds four drivers. All four use the same four classes, 10,000 inputs each, with zero left out, and give the minimum over 15 rounds, in ns per call:
  - `core_bench` and `core_bench_portable` call `uscale_dtoa_short` and `uscale_dtoa_fixed` directly, compiled with CPython's release flags;
  - `core_bench_dtoa` calls `_Py_dg_dtoa` of the baseline;
  - `core_bench_dtoa_patched` calls the patched `_Py_dg_dtoa` of `build/cpython-uscale`, as `tools/cpython_uscale.sh` last built it.

  Run each pinned (`taskset -c 7 build/harness/core_bench --json out.json`), and compare two runs with `bench/compare.py`. On the development machine, two runs taken apart can differ by a factor of two: `auto-cpufreq` turns turbo on and off, and after it turns it on the speed decays from run to run.

  To compare two versions, `bench/core_ab.py A B` runs each binary once and discards it, then runs them in rounds, four by default, in the order AB, BA, AB, BA. Each row's change is the median over the rounds of B's time over A's in the same round, so a drift favours each side equally often and a round that straddles a change of clock is ignored. Two copies of one binary then read within 2% on every row. The first version ran A before B in every round and compared the minima, and two copies read up to 7% apart, against B ([D-35](DECISIONS.md#d-35--2026-11-28--the-ab-was-biased-against-b)). Two builds can also differ by 1% to 2.5% on a row whose code did not change, because GCC lays out and pads the unchanged functions differently. So M6 judges a step two ways:
  - `bench/core_layouts.sh A/uscale.c B/uscale.c` repeats the A/B under four code layouts, built with different function and loop alignments, and prints each row's median change;
  - `core_bench --row "<class> / <op>"` runs one row alone, for its instruction count under `valgrind --tool=cachegrind`.
