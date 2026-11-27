/-
The unrounded form and the exact definition of uscale (docs/PROOF.md#model).

Source: Russ Cox, "Fast Unrounded Scaling: Proof by Ivy", 19 January 2026,
<https://research.swtch.com/fp-proof>. Everything is over ℤ, ℕ and ℚ, never ℝ (D-03).
-/
import Mathlib

namespace Uscale

/-- Cox's unrounded form ⟨z⟩ = ⌊2z⌋ ‖ (2z ≠ ⌊2z⌋): the integer part of z, then the
½ bit, then a sticky bit that is 1 when anything after the ½ bit is nonzero.
It is meant for z ≥ 0. -/
def unrounded (z : ℚ) : ℤ :=
  2 * ⌊2 * z⌋ + if (⌊2 * z⌋ : ℚ) = 2 * z then 0 else 1

/-- uscale(x, e, p) = ⟨x · 2^e · 10^p⟩, by its definition with exact rationals.
The fast C `uscale` will get its own Lean twin, `Uscale.uscale`, in M2. -/
def uscaleQ (x : ℕ) (e p : ℤ) : ℤ :=
  unrounded ((x : ℚ) * 2 ^ e * 10 ^ p)

end Uscale
