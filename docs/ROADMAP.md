# Roadmap

The plan is about 19 calendar weeks, part time, from 1 December 2026 to mid April 2027, with slack for holidays and January exams. The first result to show, a fully proven uscale in Lean, lands at the end of January 2027.

Each milestone has an **aim**: one line that says when it is finished. There are no formal gates ([D-10](DECISIONS.md#d-10--2026-11-27--a-lighter-method)).

## Milestones

The dates are targets, mapped from the plan. Correct them freely.

| M | Scope | Aim | Target |
|---|---|---|---|
| M0 | Check [SPEC.md](SPEC.md) against CPython; build the harness; pin the baseline commit; answer the tie rule; check the Ruby PR's licence | The harness reproduces Python's output for about 10⁶ inputs in all three modes, and SPEC.md lists every caller | 1–14 Dec |
| M1 | Write `Spec.lean` (Claude, since [D-15](DECISIONS.md#d-15--2026-11-27--the-owner-hands-the-project-to-claude)) and try it on about 20 floats; choose the toolchain and Mathlib; prove Lemmas 1 and 2 to calibrate the estimates | Every statement written and sanity-checked against Python | 15 Dec–3 Jan |
| M2 | Lemmas 1 to 8, modfirst, the Lean table and its header export, the large powers | uscale fully proven, no `sorry`, axioms clean | 4–31 Jan |
| M3 | C Short, the mode 0 router, the multiply layer; Lean versus C; the differential suites; the CPython suite. `short_correct` runs alongside. | Mode 0 matches dtoa.c on the random and structured suites, and CPython's test suite passes with mode 0 routed to the new code | Feb–early Mar |
| M4 | Benchmarks, then the discussion post | The post is up. PR 1 opens once a core developer responds without objecting to the approach | early Mar |
| M5 | `fixed_correct`, `exact_path_correct`, the router theorem; C FixedWidth and Exact | Modes 2 and 3 match dtoa.c on every suite, including `round(x, n)` for n from −308 to 323, and PR 2 is opened | mid Mar–mid Apr |
| M6 | Smaller and faster, in proven steps ([D-28](DECISIONS.md#d-28--2026-11-28--m6-smaller-and-faster-in-proven-steps)): the exact path cold (dropped, D-29); the exact path's division a limb at a time (D-30); the table trimmed to the range the C reads (D-31); digit strings two digits per step (D-32); mode 0 without the copy (D-33); `pow10_entry` and `trim_zeros` tried (D-34); the A/B's order bias found and fixed (D-35); `big_divmod` cold (D-36); `trim_zeros` by an inverse (D-37) | After PR 3, `dtoa.o` + `uscale.o` no bigger than today's `dtoa.o`, and no `core_bench` row more than 3% slower than at the start of M6 | done 28 Nov 2026: no row slower than at the start; the size goal missed by 910 bytes in `-O3` objects (D-36), while a PGO+LTO PR 3 interpreter is 2,936 bytes smaller than the baseline's |
| M7 | Parsing, for up to 19 digits ([D-39](DECISIONS.md#d-39--2026-11-28--m7-parsing-for-16-to-19-digits-only), [D-40](DECISIONS.md#d-40--2026-11-28--m7-done-parsing-proven-routed-and-measured)): `uscale_correct_parse`, the twin `parse_digits` and `parse_digits_correct`, `ParseCorrect` in `Spec.lean`; `uscale_strtod_digits` and a router after Gay's fast path; parsecheck against `_Py_dg_strtod`; PR 4's draft | `float(repr(x))` faster, bit-identical to `_Py_dg_strtod` on every test, proven for the inputs it takes | done 28 Nov 2026: `float(repr(x))` 2.99× faster on random doubles, 1.29× on integers; 223,754,638 answers identical to Gay's; proven, axioms clean |

Notes:
- **M3.** `short_correct` is the novel proof, and it does not hold back PR 1. If it stalls, PR 1 ships with the uscale proof plus the testing, and Short gets finished afterwards.
- **M4 to M5.** Modes 2 and 3 may be built before the discussion post gets a response (D-15). PR 2 still waits for that response, and the post itself is the owner's to make.
- **After M5:** PR 3, then the [stretch list](#stretch).
- **M6** was asked for by the owner after PR #1 was opened on their repository. It ran on the branch `efficiency`, so the reviewed branch stayed as it was until the owner asked for M6 to be merged and pushed (28 Nov 2026). Each step is kept only under D-28's rules, and a dropped step is recorded with its numbers.

## Budget

- The uscale theorems are 29 to 33 evenings ([PROOF.md](PROOF.md#theorem-map)). With Lemmas 1 and 2 done in M1, 25 to 29 are left for January. **That is about 6 to 7 evenings a week through the exams, which is close to every evening.** If January cannot give that, one of these must happen:
  - start the Lean work during M0;
  - let the end-of-January result slip;
  - decide the `native_decide` question early.
- All the proofs come to 46 to 55 evenings, plus 2 to 3 for the router theorem. The C, the harness, the testing and the benchmarks come on top.
- The P6 paper gets 3 weeks at most. It runs before or after this work, not alongside.

## The M2 rule

If M2 runs more than two weeks past its target, pause and decide in writing ([DECISIONS.md](DECISIONS.md)) between two options:
- take the `native_decide` route;
- cut parse from the large powers proof.

Don't quietly extend.

## Upstream

### The discussion post

- **When:** once mode 0 matches dtoa.c on every test, by early March. That puts it out before anyone ports the Ruby code.
- **Where:** discuss.python.org, in reply to or beside the floatium thread.
- **What:**
  - the benchmarks;
  - the proof status: what is proven and what is not;
  - a link to this repository.
- **Why evidence matters.** Core developers have resisted touching this file before. bpo message 292048 (2017) carries the line "Updating dtoa.c would be a large and error-prone task". It appears as a quote inside Mark Dickinson's message, so check who wrote it before citing it. The answer is bit-identical output, the test evidence and the proof.

### PRs

1. **PR 1: mode 0 only.** A new file holds the uscale code. `_Py_dg_dtoa` routes mode 0 there and everything else to Gay's code. It is a small diff with the biggest speedup, and easy to review.
2. **PR 2:** modes 2 and 3, with the exact fallback path.
3. **PR 3:** delete the dead digit generation code from dtoa.c. This happens only once maintainers trust the first two.

The Lean proofs live in this repository, because CPython will not vendor Lean. The C comments cite theorem names, and each PR description links this repository at a fixed commit.

### Before each PR

Explain every changed line out loud, without notes, as if to a CPython core developer.

### AI disclosure

- CPython's guidelines for AI tools ask for careful review of AI output. Triagers can label a PR to ask the author to explain it in their own words, or close it.
- Disclose Claude's role plainly, in each PR description and in the discussion post. The wording is in the [README](../README.md#ai-disclosure).
- Commits carry the owner's identity only.

### Licensing

- Sign the PSF contributor agreement before PR 1.
- If anything is borrowed from Go (BSD licence), Cox's reference code or the Ruby PR, check each licence and keep the attribution. Better still, write the C from the Lean definitions so the provenance is ours ([D-04](DECISIONS.md#d-04--2026-11-26--write-the-c-from-the-lean-definitions)).
- Check the Ruby PR's licence early. It is on the M0 to-do list in [SPEC.md](SPEC.md#m0-to-do).

## Risks

The biggest risk is not technical. It is that this ends like the GNSS project, with the machinery growing faster than the result. The defences: each milestone stays inside its aim, and no new layers get added (rule 6).

| Risk | Likelihood | What happens | Mitigation |
|---|---|---|---|
| Claude proves a weaker statement than you meant | high without controls, and higher since Claude writes `Spec.lean` too (D-15) | The headline claim is false | Evaluate each statement on concrete floats and compare with Python's own output before proving anything. Keep `Spec.lean` marked as Claude's draft until you have reviewed it, and review it before any PR. |
| `short_correct` is much harder than estimated | medium | M3 slips by weeks | Cox only argued it in prose, so it is new work. If it stalls, ship PR 1 with the uscale proof plus testing and finish Short afterwards. |
| Someone ports the Ruby C code to CPython first | medium | You lose the speed story | Have mode 0 and the discussion post out by early March. The proof still sets you apart. |
| Maintainers do not want to touch dtoa.c | medium | No merge | Staged PRs, bit-identical output, an early discussion. The Lean work and the paper stand on their own either way. |
| Kernel evaluation of the large powers is too slow | medium | The trust base grows | `native_decide`, disclosed; or a certificate the kernel checks quickly. |
| MSVC or 32-bit platforms break | medium | CI failures in review | The portable multiply is tested from week one. |
| Your time: exams, the P6 paper, other projects | high | Everything slips | Parsing is already cut. The P6 paper gets a hard limit of 3 weeks and runs before or after this work, not alongside. |

## Stretch

Only if time remains:
- Parsing, `float(str)` (SPEC_06). Taken up as M7 (D-39), for 16 to 19 digits only.
- ~~Prove that rnd₆₄ agrees with Lean core's `Float.Model`.~~ Done 27 Nov 2026 (D-22).
- ~~A CBMC check of the multiply and the field extraction ([ARCHITECTURE.md](ARCHITECTURE.md#the-link-between-lean-and-c)).~~ Done 28 Nov 2026 (D-38), with `unpack64`, `bit_length64`, `floor_div_pow2` and `digit_string`'s memory safety.
- PR 3.
