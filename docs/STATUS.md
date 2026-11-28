# Status

Update this at the end of every session ([CLAUDE.md](../CLAUDE.md#how-a-session-runs)). Keep it short. The log gets one line per session.

## Now

**M7, parsing, is done** (28 Nov 2026, [D-39](DECISIONS.md#d-39--2026-11-28--m7-parsing-for-16-to-19-digits-only), [D-40](DECISIONS.md#d-40--2026-11-28--m7-done-parsing-proven-routed-and-measured)). `_Py_dg_strtod` gets a router after Gay's fast path. An input with at most 19 significant digits goes to `uscale_strtod_digits` (`c/uscale.c`, section 13), Cox's `Parse`. It answers with the correctly rounded double, or declines: a result of 0 or infinity, or a power of ten outside the table. On a decline, Gay's code runs as before. PR 4's draft is [PR4_DRAFT.md](PR4_DRAFT.md); `USCALE_MODES=pr4` builds it.
- **Proven:** `uscale_correct_parse` (FastParse.lean, with a new 746-entry kernel check from above) and `parse_digits_correct : ParseCorrect parse_digits` (ParseProof.lean). `ParseCorrect` is new in Spec.lean, Claude's draft, checked first on 22 decimals against Python.
- **Faster:** `float(repr(x))` of random doubles 292.7 → 98.5 ns (2.99×); integers and scientific values 1.29×; financial values unchanged, on Gay's fast path. Instructions per `float(s)`: 4,457 → 1,853 on random doubles.
- **Size:** after PR 4, `dtoa.o` + `uscale.o` is 28,277 bytes, 384 more than PR 3.
- **PRs 1 to 3 are unchanged.** `tools/strip_parse.py` takes PR 4's code out of `c/` for them. PR 1's patch is byte-identical, PR 2's unchanged.
- Output seen:

```
check.sh     ok: 75 theorems, axioms within propext, Classical.choice, Quot.sound; all checks passed
twins        "lean_twin_check: OK", 150,984 cases; Q 10,936, 0 mismatches
parsecheck   10^7 random + 10^6 subnormal doubles: "OK, all 223754638 answers matched, of 253370023
             decimals, and no other declines", both multiplies; 4 planted bugs each fail the run
CPython      pr4 float subset 15/15; pr4 full suite, twice: "463 tests OK ... run=52,811 ... Result: SUCCESS"
py_strtod    baseline and pr4: 500,079 lines identical (cmp)
PRs          pr1.sh patch byte-identical to HEAD's; pr2.sh test: "PR 1 + PR 2 are exactly the tree built
             and tested in build/cpython-uscale"
cross        48 of 48 runs identical, new reference (tests/gen_reference.sha256, Q lines added)
sanitize     ASan + UBSan --gen up to 20M identical; diffcheck "OK, all 47751282 calls matched" x4; parsecheck
             under UBSan and ASan + UBSan "OK, all 22789480 answers matched"; sanitize_check: OK
clang 23     -Weverything: nothing in section 13; one more -Wreserved-identifier, the _Py_ name
```
- Committed on `autonomous`, not pushed.

**CBMC, a stretch item** (28 Nov 2026, [D-38](DECISIONS.md#d-38--2026-11-28--cbmc-proves-the-cs-leaf-functions-for-every-input)). CBMC proves, for every input, that some leaf functions of the C meet their Lean statements. They are the portable multiply (with `Uscale.mul64_split`), the bit fields, `unpack64`, `bit_length64` and `floor_div_pow2`; `digit_string` is proven memory-safe. On the code they reach, the checks also exclude out-of-bounds accesses, overflow and bad shifts. The printers' own logic is beyond CBMC: three checks of it ran past 30 minutes.
- Output seen: `tools/cbmc_check.sh`: "control: fails, as it must"; six checks, 178 properties, "cbmc_check: OK, every property holds for every input". `check.sh`: 72 theorems, axioms within the three. Twins OK on 140,048 cases. CPython, modes 0, 2 and 3, and PR 3: SUCCESS. `pr1.sh test` and `pr2.sh test` OK.
- Committed on `autonomous`, not pushed.

**M6** (28 Nov 2026, [D-28](DECISIONS.md#d-28--2026-11-28--m6-smaller-and-faster-in-proven-steps)). The owner asked whether the code could be made more efficient still. Each step is kept only under D-28's rules. It ran on the branch `efficiency`; at the owner's request (28 Nov 2026) it is merged into `autonomous` and pushed, and PR #1 takes it into `main`.
- **Where it ended.**
  - **Speed:** no `core_bench` row is slower than at the start of M6 (`build/m6/end/final/`). Core alone, by median over four layouts: random bits `short` −16.8%, `.17g` −17.5%, `.25g` −86.8%; financial −9% to −84%; scientific −3% to −80%; integer −4% to −22%. The rows closest to the start are random bits `.4f` (+0.3%) and round 2 (+0.6%). Through `_Py_dg_dtoa` the worst row is random bits round 2, +1.1%.
  - **Size:** `uscale.o` is 12,409 → 10,830 bytes. After PR 3, `dtoa.o` + `uscale.o` is 27,893 bytes, **910 over** today's `dtoa.o`. The goal of "no bigger" is missed: closing it would take `cold` on the whole exact path, which costs long fixed outputs about 70% (D-36).
  - **End to end** (`bench/bench_format.py`, each interpreter's fastest of 6 rounds, the order alternating; the speedup is the median of the per-round ratios). Against the baseline's dtoa.c, with modes 0, 2 and 3 routed:

    | ns per call, base → new | random bits | financial | scientific | integer |
    |---|---|---|---|---|
    | `repr(x)` (mode 0) | 894 → 127, **7.0×** | 239 → 75, **3.2×** | 235 → 111, **2.0×** | 367 → 78, **4.7×** |
    | `f"{x:.17g}"` (mode 2) | 694 → 190, 3.7× | 297 → 117, 2.4× | 340 → 176, 1.9× | 297 → 125, 2.3× |
    | `f"{x:.4f}"` (mode 3) | 2243 → 357, 6.3× | 142 → 112, 1.3× | 227 → 139, 1.6× | 280 → 150, 2.0× |
    | `round(x, 2)` (mode 3) | 2492 → 587, 4.2× | 173 → 145, 1.2× | 278 → 188, 1.5× | 386 → 191, 1.9× |

    Against the M6 start, `repr` is 1.09× on random bits and financial values, 1.18× on integers and 1.01× on scientific ones, and the other rows 0.99× to 1.05×: M6's gains are a few nanoseconds in operations of 75 to 600 ns.
  - **As python.org builds it** (`--enable-optimizations --with-lto`, baseline and PR 3, `build/m6/pgo/`): the PR 3 interpreter's text is **2,936 bytes smaller** than the baseline's (5,373,601 → 5,370,665; data +64 bytes). Only `dtoa.c` and `uscale.c` differ, but LTO decides across the whole binary, so this is the binary's change, not the two files'. `repr` is 1.9× to 7.7× faster, `.17g` 1.9× to 4.0×, `.4f` 1.4× to 4.5×, round 1.3× to 3.4×. Random bits `.4f` is slower there than in the `-O3` build, 498 against 357 ns: CPython's profile run rarely reaches the exact path on huge values, so GCC optimizes it for size.
- **The steps.**
  - **D-29:** the exact path `cold` was tried and dropped: random bits `.4f` +72%.
  - **[D-30](DECISIONS.md#d-30--2026-11-28--the-exact-path-divides-a-limb-at-a-time):** the exact path divides a 32-bit limb at a time (Knuth's Algorithm D), not bit by bit. `.25g` was 2 to 4 times slower than dtoa.c; now every row beats it. C only, tested against the old method by `tests/big_test.c`.
  - **[D-31](DECISIONS.md#d-31--2026-11-28--the-table-covers-308-341):** the table covers p ∈ [−308, 341], the range the C reads: 650 entries, 1,048 bytes instead of 1,248. `shiftOk` and the kernel check now cover that range.
  - **[D-32](DECISIONS.md#d-32--2026-11-28--digit_string-writes-two-digits-per-step):** `digit_string` writes two digits per division by 100, with a new twin in Digits.lean (`digit_string_eq`). A first form that counted the digits from `bit_length64` was slower, because that binary search mispredicts on values of varying size.
  - **[D-33](DECISIONS.md#d-33--2026-11-28--mode-0-writes-its-digits-in-place):** mode 0's router has the core write into the result, so `nrv_alloc`'s copy goes: the `short` rows run 5% to 17% fewer instructions through `_Py_dg_dtoa`.
  - **[D-34](DECISIONS.md#d-34--2026-11-28--pow10_entry-and-trim_zeros-tried-none-kept):** `pow10_entry` and `trim_zeros` variants, first judged on the biased A/B.
  - **[D-35](DECISIONS.md#d-35--2026-11-28--the-ab-was-biased-against-b):** `bench/core_ab.py` was biased against B by 2% to 7%. `auto-cpufreq` turns turbo on and off, and A always ran first. Now the order alternates and rows are compared in pairs; two copies of one binary read within 2%. Most of what D-30 put down to code layout was this.
  - **[D-36](DECISIONS.md#d-36--2026-11-28--big_divmod-is-cold):** `big_divmod` is `cold` (`USCALE_COLD`, empty where `__has_attribute` is missing): 557 bytes, no row moves beyond ±2.1%.
  - **[D-37](DECISIONS.md#d-37--2026-11-28--trim_zeros-tests-divisibility-by-an-inverse):** `trim_zeros` tests divisibility by multiplying by 5^−n and rotating, which also gives the quotient: financial `short` −6.1%, scientific `short` −4.7%, for 164 bytes. Its twin in TrimWord.lean is proven equal to `trim_zeros` below 2^64, by a general proof of the test.
- **Measuring.** Each step is judged by instruction count (`core_bench --row` under cachegrind) and by the median over four code layouts (`bench/core_layouts.sh`), with D-35's A/B. On this machine the clock changes under `auto-cpufreq`; a fixed clock would be better, and is the owner's call.

**The table is packed** (28 Nov 2026, [D-27](DECISIONS.md#d-27--2026-11-28--a-packed-table-of-powers-of-ten)). The owner asked whether the code could be smaller. The 12,816-byte table of 801 entries is now 1,248 bytes:
- every 16th entry in full;
- 5^r for r ≤ 27;
- a 2-bit correction per entry.

`pow10_entry` rebuilds each entry: the small powers 0 ≤ p ≤ 27 by a shift, the rest by two multiplies, a shift and the correction. Its Lean twin is word by word, and `pow10_entry_eq` proves, by a kernel check of all 801 entries, that it gives the entries the proofs use. Rerun by Claude:

```
check.sh     ok: 64 theorems, axioms within propext, Classical.choice, Quot.sound; no forbidden terms;
             regenerated header identical; all checks passed (the 801-entry kernel check takes 24 s)
twins        "lean_twin_check: OK, the C and the Lean twins agree on every case", P: 801 entries, 0 mismatches
independent  the 801 entries rebuilt in Python from the header's arrays, against exact integers: 0 bad
diffcheck    structured, boundaries, 10^6 random, 314,547 hard cases: "OK, all 41753762 calls matched", both multiplies
diff_big     10^8 random + 10^7 subnormal, seeds 2000..2011: 549,754,925 calls matched, both multiplies
cross        48 of 48 runs "identical" (host and 7 targets x 2 multiplies x 3 runs); the host's --gen
             output is byte-identical to the one before the change, on all three runs (4,574,886 cases)
sanitize     ASan + UBSan --gen up to 20M identical; diffcheck under UBSan and ASan + UBSan: "OK, all 47751282
             calls matched"; sanitize_check: OK
CPython      modes 0, 2, 3 full suite: "463 tests OK ... run=52,811 skipped=2,888 ... Result: SUCCESS";
             PR 3 full suite: the same; pr1.sh test: SUCCESS, 480,074 lines identical; pr2.sh test: applies,
             equals the tested tree; PR 3, seed 99: 480,074 format lines and 600,079 strtod strings identical
strict       gcc -Wall -Wextra -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Werror: clean (default,
             portable, NDEBUG); Lean's clang 23 -Weverything: only -Wnrvo notes in older functions and
             -Wreserved-identifier on CPython's _Py names
size         uscale.o 23,812 -> 12,409 bytes; PR 3's dtoa.o + uscale.o is 2,545 bytes over the baseline's
             dtoa.o (13,948 before); PR 1's patch 1,461 -> 845 added lines, its uscale.o 3,996 bytes
```

**Speed against the full table** (8 alternating rounds, one pinned core, medians): everyday values −2% to +2.3% in every mode; random bit patterns `repr` +5.6%, `'g'` +2.3%. `json.dumps` of prices and sensor readings unchanged; of random bit patterns +6%. That misses the owner's 3% bound on random bit patterns only, which D-27 records.

**Pushed, and CI is green** (28 Nov 2026). The owner asked for the push and a PR: `autonomous` is on GitHub, with [PR #1](https://github.com/ObvMamut/Cpython-LEAN/pull/1) into `main`. Both workflows passed on their first run.
- `ci.yml` ([run](https://github.com/ObvMamut/Cpython-LEAN/actions/runs/46139336894)): lean, the two multiply jobs, and differential, which ran the M0 check, the hard cases, diffcheck "OK, all 41753762 calls matched" on both multiplies, the test subsets for modes 0 and 023, and PR 1 and 2 as sent.
- `platforms.yml` ([run](https://github.com/ObvMamut/Cpython-LEAN/actions/runs/46139336901)), new, written by a subagent and reviewed by Claude. It covers MSVC 19.52 on Windows x64 (`_umul128`), x86 (portable) and ARM64 (`__umulh`), and Apple clang 21 on macOS arm64.
  - *core*: the core reproduced x86_64's `--gen` output on all 24 runs. mul_test found 0 mismatches in 100,001,089 cases on each path.
  - *cpython*: the pinned CPython was built with and without PR 1 + 2. The PCbuild entries work, the subset passed 15/15, and the uscale files and dtoa.c have 0 warnings. `py_format_diff` (120,074 lines) and `py_strtod_diff` (300,079 strings) were identical to the baseline, with the same SHA-256 on every platform as on Linux.

**A script bug, fixed.** `tools/cpython_uscale.sh` with a relative `USCALE_DST` failed to apply the patches, said nothing, and built the baseline. Every earlier caller passed an absolute path, so no earlier result is affected. It now makes the path absolute and stops if the patch check cannot run.

**The long run and the other platforms** (28 Nov 2026). Rerun or reviewed by Claude:

```
diff_big     tools/diff_big.sh: 10^9 random patterns + 10^8 random subnormals, all modes, 12 shards, seeds 1000..1011:
             diffcheck           5,497,561,585 calls matched, every shard "diffcheck: OK" (1698 s)
             diffcheck_portable  5,497,561,585 calls matched, every shard "diffcheck: OK" (1667 s)
             rerun after D-27 (the packed table), seeds 3000..3011 (build/d27/diff_big_1e9.log):
             diffcheck           5,497,557,595 calls matched, 12 of 12 shards "diffcheck: OK" (1413 s)
             diffcheck_portable  5,497,557,595 calls matched, 12 of 12 shards "diffcheck: OK" (1407 s)
```

The portability agent's results, reported and spot-checked by Claude (the fixed generator gives the old cases byte for byte):
- **Seven other targets** reproduce x86_64's `lean_twin_check --gen` output byte for byte, which the Lean twins agree with, on 128,886, 470,886 and 4,574,886 cases, with the default and the forced portable multiply. The targets: i386 and armhf (32-bit little endian), powerpc (32-bit big endian), aarch64 (gcc and Lean's clang), s390x and ppc64 (64-bit big endian), built in throwaway Debian containers and run under `qemu-*` user mode (`tools/cross_check.sh`). mul_test: 100,001,089 cases, 0 mismatches, on each.
- **Sanitizers** (`tools/sanitize_check.sh`, gcc 14 in a container): `lean_twin_check` under ASan + UBSan up to 20M cases, identical output and no report. diffcheck and diffcheck_portable under UBSan and under ASan + UBSan: "diffcheck: OK, all 47751282 calls matched", no report.
- **Free-threaded CPython** (`--disable-gil`, modes 0, 2 and 3): `sys._is_gil_enabled()` False; the float test subset 15/15, SUCCESS; `tests/ft_stress.py`, 32 threads × 5 passes × 200,000 values, 192,000,000 results equal to the single-threaded ones.
- **A test bug it found:** `tests/lean_twin_check.c` had two generator calls in one expression in three places, so the cases depended on the compiler's evaluation order. Now sequenced, in the order that gave the reference.

**PR 1 is packaged** (28 Nov 2026, [D-24](DECISIONS.md#d-24--2026-11-28--pr-1s-file-is-cut-from-c-by-a-script)). `tools/pr1.sh` writes `build/pr1/pr1.patch` against the pinned baseline. The patch has 11 files and 845 added lines (1,461 before D-27). 161 of them are the generated table, and `Python/uscale.c` is 271 code lines (20 functions, each byte-identical to `c/uscale.c`'s), 4.0 KB of object code in CPython's build (15.3 KB before D-27). The description and NEWS entry are in [PR1_DRAFT.md](PR1_DRAFT.md). Rerun by Claude, `tools/pr1.sh test`:

```
pr1: the patch applies to a fresh checkout of the baseline
pr1: the cut core compiles cleanly with strict warnings (default, portable multiply, NDEBUG)
make smelly  OK: all exported symbols of all libraries are prefixed with 'Py' or '_Py' ...
CPython      build/cpython-pr1, mode 0 routed: "All 15 tests OK ... run=3,363 skipped=304 ... Result: SUCCESS"
pr1: Python-level output identical to the baseline, 480074 lines
```

PR 2 is packaged the same way, on top of PR 1 (`tools/pr2.sh`, [PR2_DRAFT.md](PR2_DRAFT.md)): 4 files, 854 lines added and 34 removed. `tools/pr2.sh test`: "pr1.patch, then pr2.patch, apply to a fresh checkout" and "PR 1 + PR 2 are exactly the tree built and tested in build/cpython-uscale (modes 0, 2 and 3), NEWS entries aside". After D-26 (no mode 0 fallback in PR 1, the three patches regenerated) the full suite was rerun on exactly that tree: "463 tests OK ... run=52,811 ... Result: SUCCESS". The benchmarks above ran on that tree too.

**PR 3 is drafted** (`tools/dtoa_pr3.patch`, [PR3_DRAFT.md](PR3_DRAFT.md), [D-25](DECISIONS.md#d-25--2026-11-28--pr-3-other-modes-assert-then-return-null)). It deletes Gay's digit generation and the fallback from dtoa.c, 713 lines out and 28 in: `dtoa.o` drops from 27,863 to 17,119 bytes of code. `_Py_dg_strtod` and the 19 functions it reaches stay byte-identical; Claude checked that every function but `_Py_dg_dtoa` is unchanged from the baseline and only `d2b` and `lo0bits` are gone. Rerun by Claude in `build/cpython-pr3`:

```
CPython      USCALE_MODES=pr3 fulltest -j8: "463 tests OK ... run=52,811 skipped=2,888 ... Result: SUCCESS"; make smelly OK
format       tests/py_format_diff.py --count 200000 --seed 77: identical to the baseline, 480,074 lines
parse        tests/py_strtod_diff.py --count 200000 --seed 77: float(s) bits identical to the baseline, 600,079 strings
after D-26   the same three again, seed 88 for the diffs: SUCCESS; 240,074 lines identical; 300,079 strings identical
```

**After D-26 and the review guide's comment fixes**, rerun by Claude: `tools/check.sh` "ok: 62 theorems ... all checks passed"; `make -C harness twins` "OK, the C and the Lean twins agree on every case" (128,886 cases); `tools/pr1.sh test` as above, again SUCCESS and 480,074 identical lines; `tools/pr2.sh test` as above.

**A review guide for the owner** is drafted: [REVIEW_GUIDE.md](REVIEW_GUIDE.md). It gives a reading order for Spec.lean and for PR 1's 20 functions, an evaluated example per statement, traces of `short_digits` and of one `uscale` call with every intermediate value printed by the code, and a 19-question checklist. Writing it turned up five comment slips and the dead mode 0 fallback. All six are fixed (`4559ab4`, D-26).

**Mode 3 no longer computes the decimal exponent** (28 Nov 2026, [D-23](DECISIONS.md#d-23--2026-11-28--mode-3-without-the-decimal-exponent)). One uscale call at p = ndigits when the shift is in range, the empty result or the exact path otherwise, proven as `dtoa_mode3_fast_correct` (Mode3Fast.lean) with `DtoaMode3Correct` unchanged. Mode 3 is now faster than Gay's on every input class. Rerun by Claude on the committed code:

```
check.sh     Build completed successfully (18310 jobs); ok: 62 theorems, axioms within propext,
             Classical.choice, Quot.sound; no forbidden terms; regenerated header identical; all checks passed
diffcheck    modes 0, 2, 3, seed 2026: structured, boundaries, 4,000,000 random, 1,000,000 subnormal,
             314,547 hard cases and their negations: "diffcheck: OK, all 61746807 calls matched",
             native and forced portable multiply (3 min 57 s for both)
twins        seed 31: 242,886 cases, 0 mismatches, "lean_twin_check: OK, the C and the Lean twins agree
             on every case" (the new D set puts mode 3 at the edges of its four cases)
CPython      modes 0, 2, 3 routed: full suite "463 tests OK ... run=52,811 skipped=2,888 ... Result: SUCCESS"
             (90 s, -j16); make smelly OK
build        gcc -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wsign-conversion -Wshadow: clean, also with
             -DUSCALE_PORTABLE_MUL and -DNDEBUG (clang is not installed here; CI's clang job has not run)
```

**M3 is done, and the C for M5 is written** (27 Nov 2026, night). The C core is committed (`e1586a3`, [D-21](DECISIONS.md#d-21--2026-11-27--the-c-core)). It is translated from the Lean twins, and modes 0, 2 and 3 match Gay's dtoa byte for byte. Rerun by Claude:

```
diffcheck    c/uscale.c vs _Py_dg_dtoa, modes 0, 2, 3, seed 99: structured (every round() n in -308..323, the clamp),
             boundaries, 2,000,000 random, 500,000 subnormal, 314,547 hard cases and their negations:
             "diffcheck: OK, all 49251052 calls matched", on the native and on the forced portable multiply
twins        "lean_twin_check: OK, the C and the Lean twins agree on every case" (118,886 cases, 15 s)
CPython      mode 0 routed (PR 1): test subset, 15/15 files, 3,363 tests, SUCCESS
             modes 0, 2, 3 routed (PR 2): full suite "463 tests OK ... run=52,811 ... Result: SUCCESS" (90 s, -j16)
build        gcc 14.2 -O2 -std=c11 -Wall -Wextra -pedantic -Werror -Wconversion -Wshadow: clean, with and without
             -DUSCALE_PORTABLE_MUL and -DNDEBUG
```

The C agent reported, not rerun by Claude: 585,883,823 calls per multiply path with 10^8 random patterns and 10^7 random subnormals, 0 mismatches; Lean vs C on 1,054,886 cases; the full suite with only mode 0 routed, SUCCESS; Python-level output byte-identical to the baseline on 480,074 lines; UBSan (trap mode) and valgrind clean; five deliberately broken cores each caught.

**M4, benchmarks** (superseded by M6's figures above, which use the A/B of D-35; 28 Nov 2026, on the final tree after D-27; i7-12700H, Linux, one pinned core, `auto-cpufreq` running; `bench/bench_format.py`, the minimum over 6 alternating rounds of 15 runs each, results in `build/bench/d27/`; min-based and median-based speedups agree within 9%). Baseline `build/cpython` against `build/cpython-uscale` with modes 0, 2 and 3 routed:

| ns per call, base → new | random bits | financial | scientific | integer |
|---|---|---|---|---|
| `repr(x)` (mode 0) | 897 → 140, **6.4×** | 235 → 82, **2.9×** | 241 → 124, **1.9×** | 370 → 92, **4.0×** |
| `f"{x:.17g}"` (mode 2) | 621 → 191, 3.2× | 306 → 130, 2.3× | 343 → 179, 1.9× | 303 → 135, 2.2× |
| `f"{x:.4f}"` (mode 3) | 2288 → 363, 6.3× | 154 → 114, 1.3× | 233 → 144, 1.6× | 301 → 160, 1.9× |
| `round(x, 2)` (mode 3) | 2483 → 595, 4.2× | 175 → 148, 1.2× | 278 → 188, 1.5× | 373 → 221, 1.7× |

- Mode 0, which is PR 1, is 1.9 to 6.4 times faster. Mode 2 is 1.9 to 3.2 times faster (3.7 by medians on random bits), and mode 3 1.2 to 6.3 times. The runs before D-27 (`build/bench/d26/`, with the full table) were within a few percent, slightly faster on random bits (D-27).
- Whole operations on 200,000 floats (`json.dumps`, and `f"{x:.3f}"` joined into one string; the best of 7): prices with two decimals 38.4 → 17.4 ms and 34.0 → 30.0 ms; sensor-like readings 81.7 → 19.1 ms and 33.2 → 28.3 ms; random bit patterns 183.9 → 30.2 ms and 469.2 → 91.6 ms.
- Before D-23, mode 3 was slower than Gay's on scientific `.4f` (0.85×), integer `.4f` (0.57×) and scientific `round` (0.89×).
- Mode 3's slowest remaining inputs take the exact path with a denominator other than 1, such as integers in [2^47, 2^48) at `.4f`, through bit-by-bit division (D-23).
- Code size: `c/uscale.c` has 757 code lines and 12.4 KB of object code in CPython's build, 1.2 KB of it the packed table (D-27; the full table was 12.8 KB); dtoa.c has 1,978 code lines and 27.0 KB, but that includes `strtod`, which stays.


**M1 is done** (27 Nov 2026, night). Claude wrote `lean/Uscale/Spec.lean` under D-15, and it is still a draft for the owner to review ([D-16](DECISIONS.md#d-16--2026-11-27--the-shape-of-speclean) lists its choices).
- **Checked against CPython before proving.** `tools/spec_check.sh` computes reference outputs from `Spec.lean`'s definitions and compares them with the pinned build's own `_Py_dg_dtoa`. The cases are 30 edge floats in modes 0, 2 and 3 over many ndigits, every power of two, exact-tie families, and 20,000 random patterns. Eight mutated specs each differ from dtoa:
  - rnd₆₄ ties away from zero;
  - mode 0 ties to odd;
  - mode 0 rounding to L digits instead of taking the closest;
  - mode 3 ties away from zero;
  - mode 3 empty decpt off by one;
  - mode 2 without max(1, ·);
  - mode 3 without the clamp;
  - mode 2 ties away from zero.

  So the cases exercise each of those parts. The mode 0 reference is a bounded search, sound by `rnd64_convex`. Nothing in Lean ties it to `IsShortest` yet.
- **Proven about the spec:**
  - `rnd64_eq_some_iff`: rnd₆₄ is exactly the round trip interval, closed iff m is even, skewed below powers of two, open at 2^1024 − 2^970;
  - `isShortest_unique`: `Mode0Spec` determines dtoa's output.

```
spec_check   SpecCheck: 79918 cases ... mode 0: 26359/0  mode 2: 26299/0  mode 3: 27260/0 (cases/mismatches)
             mode 0: the longest search stopped at L = 17; past 17 digits: 0
             controls (i)-(viii): 11, 330, 94, 2076, 7273, 904, 308, 1937 differing cases
             SpecCheck: OK, the reference matches dtoa on every case (165 s)
check.sh     Build completed successfully (18288 jobs); 22 theorems, axioms within propext,
             Classical.choice, Quot.sound; no sorry, admit, axiom or native_decide outside comments
```

**M3 and M5 are under way.** The work has moved ahead of the order in the roadmap.
- **Proven:**
  - **Short at the exact level**, the novel proof: `short_q_unpack_correct : ShortCorrect (short_q on unpack64)`. Cox's Short, with uscale replaced by its exact value, returns the shortest round tripping decimal, the closest one, ties to even. One departure from Cox's prose: at 2 · 2^−1074 the window reaches below 10, so a one-digit decimal at a finer exponent competes with 10 ([PROOF.md](PROOF.md#theorem-map)).
  - **The optimized 64-bit uscale is exact** on every input Short and FixedWidth give it (`uscale_correct`, `uscale_correct_of_shiftOk`), with the table in Cox's hi · 2^64 − lo form. It needs an upper bound that Theorem 1 does not give, now a kernel check (`checkFast`, [D-18](DECISIONS.md#d-18--2026-11-27--the-tables-c-form-and-pe-from-a-formula)).
  - FixedWidth at the exact level; the mode 2 and mode 3 routers over it (`dtoa_mode2_correct_q`, `dtoa_mode3_correct_q`); the exact path and its 2560-bit bound; the exact decimal exponent; the mode 0 router given any correct Short; the twins of Cox's logarithms and unpack64.
- **The C infrastructure** is committed ([D-17](DECISIONS.md#d-17--2026-11-27--how-the-new-c-plugs-into-cpython)): the 64 × 64 multiply (0 mismatches on 10^8 random pairs, native and portable paths, rerun by Claude), the router patch, the patched CPython build, the diffcheck driver.
- **The end to end theorems are proven** for the word-level twins in Twins.lean, which the C translates: `short_correct : ShortCorrect short_digits`, `fixed_correct : FixedCorrect fixed_width`, and `dtoa_mode0_correct`, `dtoa_mode2_correct`, `dtoa_mode3_correct` on the router twin `dtoa`, for every 64-bit pattern and every C `int` ndigits (TwinsProof.lean). With this, every Lean row of the theorem map is closed, M5's included. Still a draft for review: Spec.lean's statements.
- **The buffer sizes the C relies on are proven** (Bounds.lean): at most 17 digits in mode 0, at most 767 in modes 2 and 3 (attained), decpt within a 32-bit `int`.
- **Spec.lean was reviewed independently** by an agent that did not write it ([D-20](DECISIONS.md#d-20--2026-11-27--an-independent-review-of-speclean-and-its-fixes)). No statement was wrong; nine wording and scope findings, all fixed. SpecRef.lean now proves that each `Mode*Spec` has exactly one solution, a computable reference, and `tools/spec_check.sh` compares that reference with dtoa (rerun: SpecCheck OK, exit 0, the eight controls differ as before).
- **In progress:** the C core written from the twins, with its differential tests; the generated hard cases for the structured suite; rnd₆₄ against Lean core's `Float.Model` (a stretch item).

```
check.sh     27 Nov 2026, with SpecRef.lean and Bounds.lean: 53 theorems, axioms within propext,
             Classical.choice, Quot.sound; no sorry, admit, axiom or native_decide outside comments;
             the regenerated header is identical apart from the commit line; all checks passed
table        801 entries in the hi·2^64 − lo form vs exact Python: 0 bad (rerun by Claude)
mul-test     100,001,089 pairs, 0 mismatches, native, portable, and the 16-bit reference
```

**M2 is done**, overnight on 27 Nov 2026, ahead of its January target. The same session also did M0 and Claude's part of M1. Then the owner handed the project to Claude ([D-15](DECISIONS.md#d-15--2026-11-27--the-owner-hands-the-project-to-claude)): Claude now writes `Spec.lean` too, and milestones run back to back.

The work is committed on the branch `autonomous`, pushed, with PR #1 into `main` open for the owner's review.

- **uscale is proven for |p| ≤ 400**, at the widths printing (b ≤ 55, m ≥ 66) and parsing (b ≤ 64, m ≥ 73) use. The theorems are `scale_correct_print` and `scale_correct_parse`, which are Cox's Theorem 1. Lemmas 1 to 10 and `modfirst_correct` sit underneath ([PROOF.md](PROOF.md#theorem-map)).
- **The large powers run in the kernel**, through `decide +kernel`, in 34 s. `native_decide` is not used ([D-14](DECISIONS.md#d-14--2026-11-27--the-large-powers-run-in-the-kernel-without-native_decide)).
- **The table.** `pmNat` is proven equal to ⌈10^p / 2^pe⌉ and to fit in 128 bits. `tools/export_pow10.sh` writes `c/uscale_pow10.h` from it. Its format was settled in M3 (D-18).
- **Where the Lean departs from Cox's text**, all recorded in [PROOF.md](PROOF.md#where-the-definitions-are-and-where-the-lean-departs-from-cox):
  - the sign of m;
  - pmℝ for pm in Scaleℝ;
  - a step in Lemma 8 ("m + b ≤ 128") that the stated cases don't imply, which the Lean proof avoids;
  - modfirst, which is a different program with the same specification.

The output seen on 27 Nov 2026, after `rm -rf lean/.lake/build`, condensed:

```
lake build      ✔ Built Uscale.LargePow (34s) ... Build completed successfully (18268 jobs).
#print axioms   18 theorems: [propext, Classical.choice, Quot.sound]; checkAll_print, checkAll_parse: [propext]
grep            no sorry, admit, axiom or native_decide in lean/Uscale (a doc comment names native_decide)
export          regenerated header identical; 801 entries vs exact Python integers: 0 mismatches;
                cc -std=c11 -Wall -Wextra -pedantic -Werror: clean
random          scale = uscaleQ on 3000/3000 samples with b ≤ 55, m ≥ 66, |p| ≤ 400 (2943 inexact);
                2803/3000 when m may be as small as 1
Cox's controls  check fails for b=55 m=63 (p=167) and b=64 m=72 (p=−93); passes for b=55 m=64
modfirst        agrees with brute force for every input with m ≤ 40, and with Cox's three Ivy examples
```

The one remaining warning is Lake's advice to add `module` to files that import Mathlib.

**M1, Claude's part, is done.**
- elan 4.4.0 is in `~/.elan`, installed without edits to the shell profile.
- Lean v4.36.0 and Mathlib v4.36.0 are pinned ([D-13](DECISIONS.md#d-13--2026-11-27--lean-v4360-with-mathlib-v4360)).
- Lemmas 1 and 2 are proven.

**M0 is done.**
- **Baseline.** Pinned at `cb9d78f2`.
- **Harness.** `pycheck` reproduces Python's `repr`, `format` and `round` with 0 mismatches over 1,021,392 inputs. The first output line is verbatim, and the other lines are condensed:

  ```
  pycheck: CPython cb9d78f2b75bf2185c139c8fbd3d3c0bc03f693e, seed 20261127, 21392 structured + 1000000 random inputs, 68.0 s
  repr 1021392/0  e 1663152/0  g 1663152/0  f 1727328/0  round 14506603/0  shape 20581627/0   (cases/mismatches)
  ```

- **The tie rule** is answered in [SPEC_01](SPEC.md#spec_01-mode-0).
- **The Ruby PR's licence** is Go's BSD 3-clause ([SPEC.md](SPEC.md#m0-to-do)).

**Not covered** (as of 28 Nov 2026):
- dtoa.c itself on 32-bit and big-endian Linux: there only the core ran, against x86_64's answers, which dtoa.c and the Lean twins agree with. On Windows and macOS, CI compares the patched build with dtoa.c's at the Python level;
- clang on big endian. Clang ran as Lean's (aarch64, under QEMU) and Apple's (macOS arm64, in CI);
- `_decimal`'s C tests, skipped in every local build, the baseline's included: the host has no libmpdec. `_decimal` does not call dtoa;
- in CI: the 10⁹ runs, the QEMU targets, the sanitizers and the full test suite. Those are run by hand, as recorded here;
- PR 3 with MSVC: CI builds PRs 1 and 2 only.

## Next

1. **Claude.**
   - Nothing planned is left: M7 was the last stretch item. Open threads, if the owner wants them: CI does not build PR 4's tree (its router has not met MSVC); extending the table below −308 would let 17-digit values under 1e−292 take the new path; and a PGO+LTO measurement of PR 4.
2. **The owner, whenever there is time.** None of this blocks Claude.
   - Review `main` before anything goes upstream. Start with the statements in `Spec.lean`, then the departures from Cox in PROOF.md and D-18's finding. M6's new proofs are Digits.lean (D-32) and TrimWord.lean (D-37). M7 adds `ParseCorrect` to Spec.lean (REVIEW_GUIDE §7b) and FastParse.lean, Parse.lean and ParseProof.lean.
   - Decide whether PR 4 is wanted upstream, and when: it needs only PR 1's file (PR4_DRAFT.md, "Order").
   - Two of M6's calls are yours to revisit: `cold` on the whole exact path would meet the size goal for about 70% on long fixed outputs (D-36), and a fixed clock for benchmarks would remove D-35's cause.
   - Choose a licence for the repository (DECISIONS, Open).
   - Edit and make the discussion post (`docs/DISCUSSION_DRAFT.md`). Its figures need a rerun at the commit being posted.

## Stuck

Nothing. Under rule 5, when a proof stalls for about an hour, write the obstacle here:
- the goal;
- what was tried;
- why it fails.

## Log

- 2026-11-27: wrote the docs architecture (9 files) from the plan of 26 Nov 2026.
- 2026-11-27: made this a git repo and published it at github.com/ObvMamut/Cpython-LEAN (public).
- 2026-11-27: M0. Pinned `cb9d78f2`, wrote the harness (0 mismatches on 1,021,392 inputs), audited SPEC.md, answered the tie rule, checked the Ruby PR's licence.
- 2026-11-27: M1, Claude's part. Set up Lean v4.36.0 and Mathlib (D-13, a draft), and proved Lemmas 1 and 2.
- 2026-11-27 (night): M2. Lemmas 3 to 10, modfirst, the table and its export, and Theorem 1. The kernel check takes 34 s, without `native_decide` (D-14).
- 2026-11-27 (night): the owner handed the project to Claude (D-15). Committed M0 to M2 on the branch `autonomous`.
- 2026-11-27 (night): M1. Spec.lean (Claude's draft, D-16), checked against dtoa on 79,918 cases with eight mutation controls. Proved the rnd₆₄ theory, the logs and unpack64, and modes 2 and 3 at the exact level.
- 2026-11-27 (night): M3/M5 Lean side closed. Short, the fast uscale (D-18), the word-level glue, the end to end router theorems, the spec reference (each statement has one solution), the buffer bounds. Spec.lean reviewed independently (D-20). C infrastructure (D-17), a CI workflow not yet run (D-19), benchmark scripts and a draft of the discussion post.
- 2026-11-27 (night): the C core from the twins (D-21), the hard cases, rnd₆₄ against Lean core (D-22), the PR 1 draft.
- 2026-11-28: mode 3 without the decimal exponent (D-23), proven; mode 3 is now faster than Gay's on every class.
- 2026-11-28: PR 1 and PR 2 packaged (D-24), PR 3 drafted (D-25), no mode 0 fallback (D-26); the 10⁹ run, seven other targets, sanitizers and a free-threaded build, all clean; a review guide for the owner.
- 2026-11-28: the table packed into 1,248 bytes (D-27), proven by a kernel check of all 801 entries; Windows and macOS CI added; a silent failure in cpython_uscale.sh fixed.
- 2026-11-28: M6 started on `efficiency` (D-28) with core_bench; the exact path `cold` tried and dropped (D-29); the exact path's division a limb at a time (D-30), faster than dtoa.c on every row and 456 bytes smaller.
- 2026-11-28: the table trimmed to [−308, 341] (D-31), 650 entries proven by the kernel; PR 3 is now 1,897 bytes over dtoa.o.
- 2026-11-28: `digit_string` two digits per step (D-32), with its twin proven; a slowdown traced to `bit_length64`'s branches; PR 3 is now 1,359 bytes over dtoa.o.
- 2026-11-28: mode 0 writes its digits in place (D-33); PR 3 is now 1,303 bytes over dtoa.o.
- 2026-11-28: `pow10_entry` and `trim_zeros` variants tried, none kept (D-34).
- 2026-11-28: `core_ab.py`'s order bias found and fixed (D-35); `big_divmod` cold, 557 bytes (D-36); `trim_zeros` by an inverse, with TrimWord.lean (D-37).
- 2026-11-28: M6 done. No row slower than at its start; `repr` 2.0 to 7.0 times dtoa.c's speed; PR 3 910 bytes over today's `dtoa.o`; `diff_big` at 10^9 on the final code.
- 2026-11-28: at the owner's request, `efficiency` merged into `autonomous` and pushed; PR #1 merges it into `main`.
- 2026-11-28: PR #1 merged into `main` at the owner's request, after green CI (24 jobs). CBMC proves the C's leaf functions for every input (D-38).
- 2026-11-28: M7 done (D-40). Parsing for up to 19 digits proven (`parse_digits_correct`) and routed in PR 4's draft; `float(repr(x))` 2.99× faster on random doubles; 223,754,638 answers identical to `_Py_dg_strtod`.
