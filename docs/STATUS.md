# Status

Update this at the end of every session ([CLAUDE.md](../CLAUDE.md#how-a-session-runs)). Keep it short. The log gets one line per session.

## Now

**M2 is done**, overnight on 27 Nov 2026, ahead of its January target. The same session also did M0 and Claude's part of M1. Then the owner handed the project to Claude ([D-15](DECISIONS.md#d-15--2026-11-27--the-owner-hands-the-project-to-claude)): Claude now writes `Spec.lean` too, and milestones run back to back.

The work is committed on the branch `autonomous`, not on `main`, and nothing is pushed.

- **uscale is proven for |p| ≤ 400**, at the widths printing (b ≤ 55, m ≥ 66) and parsing (b ≤ 64, m ≥ 73) use. The theorems are `scale_correct_print` and `scale_correct_parse`, which are Cox's Theorem 1. Lemmas 1 to 10 and `modfirst_correct` sit underneath ([PROOF.md](PROOF.md#theorem-map)).
- **The large powers run in the kernel**, through `decide +kernel`, in 34 s. `native_decide` is not used ([D-14](DECISIONS.md#d-14--2026-11-27--the-large-powers-run-in-the-kernel-without-native_decide)).
- **The table.** `pmNat` is proven equal to ⌈10^p / 2^pe⌉ and to fit in 128 bits. `tools/export_pow10.sh` writes `c/uscale_pow10.h` from it. The range and the format stay provisional until M3 ([ARCHITECTURE.md](ARCHITECTURE.md#powers-of-ten-table)).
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

**Not covered:**
- 32-bit, big endian and MSVC;
- the 10⁹ nightly runs, which start in M3;
- a free-threaded build of the baseline;
- CI, which does not exist yet, so the axiom, `sorry` and header checks are run by hand.

## Next

1. **Claude: close M1.** Write `lean/Uscale/Spec.lean`, encoding the SPEC_01 tie rule. Then try each statement on about 20 floats, including the SPEC_01 examples, against Python's own output.
2. **The owner, whenever there is time.** None of this blocks Claude.
   - Review the branch `autonomous`, then merge it into `main`. Start with the departures from Cox in PROOF.md, then the statements in `Spec.lean`.
   - Choose a licence for the repository (DECISIONS, Open).
3. **M3.** C Short, the mode 0 router and the multiply layer. M3 also has to settle three things that M2 left provisional, and each needs a Lean twin:
   - the table's range and format (hi · 2^64 + lo, or Cox's hi · 2^64 − lo);
   - how C gets pe(p);
   - the fast uscale itself.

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
