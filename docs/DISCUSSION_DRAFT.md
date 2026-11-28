# Draft: the discuss.python.org post (M4)

**Claude's draft. The owner edits it, decides whether to post, and posts it** ([CLAUDE.md](../CLAUDE.md#autonomy)). Where: in reply to or beside the floatium thread ([ROADMAP.md](ROADMAP.md#the-discussion-post)). Every figure marked **TODO** must come from a run the owner can repeat, with the command next to it.

Before posting, check:
- the benchmark table is filled from `bench/bench_format.py` on both builds, with the machine named;
- the test counts are the latest from docs/STATUS.md;
- every claim under "What is proven" names a theorem that is in the repository at the linked commit;
- the commit link is fixed, not a branch.

---

**Title:** A proven-correct replacement for dtoa.c's float-to-string core (Cox's uscale), bit-identical output

Hi all. Following the floatium thread on faster float formatting, I've been working on a different route to the same speedup. It replaces the digit generation inside `Python/dtoa.c` with Russ Cox's uscale algorithm. It keeps `_Py_dg_dtoa`'s interface and its output, byte for byte, and comes with a machine-checked proof of the algorithm.

**What changes.** `_Py_dg_dtoa` becomes a router.
- Mode 0 (`repr`, `str`) goes to Cox's shortest printer.
- Modes 2 and 3 (`'e'`, `'f'`, `'g'` formatting and `round(x, n)`) go to his fixed-width printer: one uscale call, when at most 18 digits are needed in mode 2 and whenever the scaling fits in mode 3. Everything else goes to a small exact path on fixed-size integers.
- Special values, the 53-bit precision brackets and the `_Py_dg_freedtoa` contract stay as they are.
- Parsing, `_Py_dg_strtod`, is not touched.

The plan is three small PRs: mode 0 first, then modes 2 and 3, then deleting the dead code from dtoa.c once the first two are trusted.

**Output is unchanged.** The new code is compared with the current dtoa.c directly, by calling `_Py_dg_dtoa` from a pinned build:
- **TODO** random bit patterns per mode, structured inputs, the hardest cases for each exponent, and `round(x, n)` for n from −308 to 323, with 0 differences;
- CPython's full test suite on the patched interpreter: **TODO**.

**Speed.** Mode 0, which is what PR 1 changes, measured with `bench/bench_format.py` (the stdlib `timeit`, nanoseconds per call, each interpreter's fastest of 6 rounds of 15 runs, the order alternating, and the speedup as the median of the per-round ratios; i7-12700H, Linux, one pinned core; **TODO: rerun at the commit being posted**):

| `repr(x)` | random bits | financial | scientific | integer |
|---|---|---|---|---|
| current dtoa.c | 894 | 239 | 235 | 367 |
| uscale | 127 | 75 | 111 | 78 |
| speedup | 7.0× | 3.2× | 2.0× | 4.7× |

Formatting with `'g'` and `'e'` (mode 2, PR 2) is 1.9 to 3.7 times faster, and with `'f'` or `round(x, n)` (mode 3, PR 2) 1.2 to 6.3 times, on the same four classes (the full table is in `docs/STATUS.md`). In whole operations on 200,000 floats, `json.dumps` of prices with two decimals takes 17 ms instead of 38, of sensor-like readings 19 ms instead of 82; `f"{x:.3f}"` over the same values gains about 15%, since there the old code was already quick and Python's own formatting dominates.

**Size.** The new code adds about 0.9 KB of object code, code and table, once PR 3 removes Gay's digit generation, and 3.8 KB with PR 1 alone. In a PGO+LTO build the PR 3 interpreter is 2.9 KB smaller than today's. Its table of powers of ten is packed into 1.0 KB: every 16th entry in full, and the code rebuilds the others, proven exact for all 650 it reads.

**What is proven.** In Lean 4 with Mathlib, against an exact rational model of binary64 and of round to nearest, ties to even:
- for every finite double, the shortest printer returns the shortest decimal that rounds back to it, the closest such decimal, with ties to the even digit (`short_correct`);
- the fixed-width printer returns the correctly rounded n-digit decimal, for n ≤ 18 (`fixed_correct`);
- `_Py_dg_dtoa`'s modes 0, 2 and 3, as the router computes them, meet their specification for every bit pattern and every `ndigits` (`dtoa_mode0_correct`, `dtoa_mode2_correct`, `dtoa_mode3_correct`);
- underneath: Cox's Theorem 1 (uscale is exact for |p| ≤ 400) and his optimized 64-bit uscale. The latter needed one extra bound that his written proof does not give; it is now a kernel-checked computation.

The proofs use no `sorry` and no `native_decide`. The only axioms are Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). The statements are in one file, `lean/Uscale/Spec.lean`. Before any proof, they were run against the current dtoa.c on about 80,000 cases, including ties and the limits of `ndigits`, with no differences.

**What is not proven.** That the C implements the Lean definitions. The C is a line-by-line translation of the Lean "twins". Each C function names its twin and the theorem that covers it. The table of powers of ten is generated from Lean into the C header. The C is tested against the Lean definitions directly, as well as against dtoa.c. That is evidence, not proof.

**How it was made.** The Lean proofs and the C translation were written by Claude (Anthropic), working under rules in the repository. I have reviewed **TODO: what the owner has reviewed** and can explain every line of what goes into a PR. The statements in `Spec.lean` are the part to read most carefully.

**Questions for core developers.**
1. Is replacing dtoa.c's digit generation, in staged PRs with bit-identical output, an approach you would review?
2. Would you prefer the new code in a separate file (as now, `Python/dtoa_uscale.c` or similar) or inside dtoa.c?
3. Is there anything about the 32-bit, big-endian or MSVC paths you would want tested before PR 1?

Repository, at a fixed commit: **TODO link**.
