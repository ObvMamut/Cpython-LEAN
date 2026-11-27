# CLAUDE.md

This repo replaces the digit generation core of CPython's `Python/dtoa.c` with a C11 implementation of Russ Cox's uscale algorithm. It proves in Lean 4 that the algorithm is correct, and upstreams it in small PRs.

**The claim.**
- For every finite binary64 value, the shortest printer returns the shortest decimal that round trips. When several qualify, it picks the closest.
- The fixed printers return the correctly rounded decimal, ties to even.
- The algorithms are proven in Lean against an exact rational model.
- The C matches CPython's current output bit for bit on every test.

**What is proven.** The algorithms, over integers and rationals. **What is not.** That the C implements them. A shared generated table, line by line structure and differential testing tie the two together, but none of that is a proof. Say so plainly everywhere. More in [README.md](README.md).

## How a session runs

1. Read [docs/STATUS.md](docs/STATUS.md), then the milestone's row and notes in [docs/ROADMAP.md](docs/ROADMAP.md).
2. Work through the milestones in order, without waiting for the owner. When one is done, go on to the next.
3. After each milestone, and before stopping, update STATUS.md with:
   - what got done;
   - what is next;
   - what is stuck;
   - the test or check output you actually saw.
4. Commit at the end of each milestone, and at any other good checkpoint (see Autonomy).

## Autonomy

The owner has handed the project to Claude ([D-15](docs/DECISIONS.md#d-15--2026-11-27--the-owner-hands-the-project-to-claude)). Claude decides, does the work and records each decision in DECISIONS.md. It doesn't ask first. The owner can revise any decision later.

**Commits.**
- Claude commits on the branch `autonomous`, and the owner merges it into `main`.
- Commits use the owner's git identity only. No Claude trailer or attribution: that is a global rule, and a hook enforces it.

**What stays with the owner**, because it is public, legal, or in the owner's name:
- pushing to GitHub;
- the discussion post on discuss.python.org;
- issues and PRs on python/cpython, including the separate dtoa.c bug reports below;
- the PSF contributor agreement;
- the repository's licence;
- the review before anything goes upstream: every line, starting with the statements in `Spec.lean`, and being able to explain it without notes.

Claude prepares all of these, as drafts in `docs/` or on the branch, and leaves the final step to the owner. The hard lines in the owner's global `~/.claude/CLAUDE.md` still apply: no paid or metered services, no secrets, no Claude on a commit.

## Rules

1. Claude writes `lean/Uscale/Spec.lean` (D-15). The guard against proving a weaker statement than intended is now a check plus a later review:
   - before proving a statement, evaluate it on about 20 concrete floats and compare with Python's own output;
   - mark the file as Claude's draft until the owner has reviewed it;
   - when a statement changes, record why in DECISIONS.md.
2. No `sorry` in anything called done. Claude may add an axiom or use `native_decide` when it is needed. Record it in DECISIONS.md first, and disclose it in the README's trust base.
3. Milestones run back to back. There is no limit per session.
4. Every C function names its Lean twin and the theorem that covers it.
5. If a proof has resisted about an hour of attempts, write the obstacle under **Stuck** in STATUS.md. Then move to other work and come back with a new idea, rather than trying variations.
6. New hypotheses, studies, tools or process layers are Claude's call. Add one only when a milestone needs it, and record it in DECISIONS.md. Machinery growing faster than the result is still the main risk ([ROADMAP.md](docs/ROADMAP.md#risks)).

Also:
- The aim is zero diffs against Gay's dtoa.c. A diff is our bug, unless dtoa.c is the one that is wrong. Then it becomes a separate bug report, never a silent change.
- Don't quietly change a test's expected value to make it pass. Say so instead.
- `c/uscale_pow10.h` is generated from Lean. Never edit it by hand.
- Don't confuse the two "spec" files:
  - `docs/SPEC.md` is CPython's contract, and anyone may correct it.
  - `lean/Uscale/Spec.lean` holds the main theorem statements (rule 1).

## Where things are

| Need | Read |
|---|---|
| CPython's contract: entry points, modes, callers | [docs/SPEC.md](docs/SPEC.md) |
| How the C is built: router, paths, table, multiply, C rules | [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) |
| Lean model, statements, theorem map, trust base | [docs/PROOF.md](docs/PROOF.md) |
| Oracle, test suites, benchmarks | [docs/TESTING.md](docs/TESTING.md) |
| Milestones, dates, upstream plan, risks | [docs/ROADMAP.md](docs/ROADMAP.md) |
| Where we are | [docs/STATUS.md](docs/STATUS.md) |
| What was decided, and why | [docs/DECISIONS.md](docs/DECISIONS.md) |

Folders appear as the milestones create them:

```
lean/     Lake project "Uscale"; lean/Uscale/Spec.lean holds the main statements
c/        the C implementation; c/uscale_pow10.h is generated from Lean
harness/  calls Gay's _Py_dg_dtoa directly; differential drivers
tests/    structured inputs, fuzz harness
bench/    pyperf scripts
tools/    table export and check scripts
docs/     the files above
```

## Conventions

**Lean**
- Use ℤ, ℕ and ℚ, never ℝ.
- A C function's Lean twin has the same identifier, in snake_case, inside namespace `Uscale`, so one grep finds both.
- Theorem names follow the theorem map in [docs/PROOF.md](docs/PROOF.md).

**C**
- Follow the rules in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md#rules-for-the-c): C11, PEP 7, no heap in the fast path, no global mutable state, no dependence on the floating point environment.
- Write the C from the Lean definitions, not from Go's or the Ruby PR's code (D-04).
- Put a twin comment on every function:

```c
/* Lean twin: Uscale.short_digits (lean/Uscale/Short.lean)
 * Covered by: Uscale.short_correct */
```
