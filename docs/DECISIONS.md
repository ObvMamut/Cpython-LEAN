# Decisions

This file has one short block per decision. Claude drafts, and the owner agrees.

Rule 2 exceptions are recorded here before they happen: an axiom, `native_decide`, or a `sorry` left in something called done.

Each entry has a heading, `D-NN · YYYY-MM-DD · title`, followed by the decision and the reason for it, in a sentence or two.

## Decided

### D-01 · 2026-11-26 · Formatting only; parsing out of scope

`_Py_dg_strtod` stays Gay's code. Gains on short inputs are about 1×, and the contract surface is larger. Parsing is a stretch goal.

### D-02 · 2026-11-26 · Own binary64 model, not FloatSpec

The model is self-contained, with its own rnd₆₄, because FloatSpec still has open `sorry`s. Agreement with Lean core's `Float.Model` is a stretch goal.

### D-03 · 2026-11-26 · Integers and rationals, never reals

Every quantity is a power of 2 or 10 times an integer, so equality is decidable and no analysis is needed.

### D-04 · 2026-11-26 · Write the C from the Lean definitions

The C is a line by line translation of the Lean definitions, with twins (CLAUDE.md rule 4), so the provenance is ours. Reading Go's code or the Ruby PR is fine once its licence is checked. Copying from them is not the plan.

### D-05 · 2026-11-26 · Staged upstreaming, mode 0 first

The order is PR 1 (mode 0), then PR 2 (modes 2 and 3 with the exact path), then PR 3 (deleting dead code). Ask on discuss.python.org before building modes 2 and 3.

### D-06 · 2026-11-26 · Lean stays out of CPython

CPython will not vendor Lean. The C comments cite theorem names, and each PR links this repository at a fixed commit.

### D-07 · 2026-11-26 · strtod and _dtoa_state stay

The per-interpreter big integer pools, with `_PyDtoa_Init` and `_PyDtoa_Fini`, stay until parsing is replaced too.

### D-08 · 2026-11-26 · 19 weeks, not 3

The schedule runs from 1 December 2026 to mid April 2027. It replaces the three-week plan from October.

### D-09 · 2026-11-27 · Docs architecture

There are nine files, each owning its facts, listed in the map in [CLAUDE.md](../CLAUDE.md#where-things-are). Every fact lives in one place, and the other files link to it.

### D-10 · 2026-11-27 · A lighter method

What changes:
- There are no frozen tests or harness, no formal gates and no pasted-output logs.
- Each milestone has a one-line aim ([ROADMAP.md](ROADMAP.md#milestones)).
- Claude writes the harness in M0.

What stays: the owner alone edits `Spec.lean`, because it is the main guard against proving a weaker statement than intended.

Why: the owner wants a method "a tad less professional" than the plan of 26 Nov 2026.

## Open

| Question | Decide in |
|---|---|
| The CPython baseline commit | M0 |
| The Lean toolchain version, pinned in `lean-toolchain` | M1 |
| Mathlib, or Lean core only. Mathlib saves proof effort (lemmas about ℚ, floor, `norm_num`) and adds no axioms, but it costs build time. | M1 |
| The licence for this repository. It is public on GitHub since 27 Nov 2026 without one, so all rights are reserved by default. | now |
| `native_decide` for the large powers, only if `decide +kernel` is too slow | M2 |
