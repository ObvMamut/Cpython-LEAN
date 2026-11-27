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
2. Work on that one milestone.
3. Before stopping, update STATUS.md with:
   - what got done;
   - what is next;
   - what is stuck;
   - the test or check output you actually saw.

## Rules

1. Never edit `lean/Uscale/Spec.lean`. The owner writes it. If a statement looks wrong, stop and say why.
2. No `sorry` in anything called done. Ask before adding an axiom or using `native_decide`, and record the answer in [docs/DECISIONS.md](docs/DECISIONS.md).
3. One milestone per session.
4. Every C function names its Lean twin and the theorem that covers it.
5. If a proof has resisted about an hour of attempts, stop. Write the obstacle under **Stuck** in STATUS.md instead of trying variations.
6. No new hypotheses, studies or reporting layers that a milestone does not ask for.

Also:
- The aim is zero diffs against Gay's dtoa.c. A diff is our bug, unless dtoa.c is the one that is wrong. Then it becomes a separate bug report, never a silent change.
- Don't quietly change a test's expected value to make it pass. Say so instead.
- `c/uscale_pow10.h` is generated from Lean. Never edit it by hand.
- Don't confuse the two "spec" files:
  - `docs/SPEC.md` is CPython's contract, and anyone may correct it.
  - `lean/Uscale/Spec.lean` holds the owner's theorem statements (rule 1).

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
lean/     Lake project "Uscale"; lean/Uscale/Spec.lean is the owner's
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
