/-
The round trip interval of a positive finite double (docs/SPEC.md, SPEC_01).

Definitions only. lean/Uscale/Rnd64.lean proves that they describe rnd₆₄:
for a positive finite pattern b and y ≥ 0, rnd64 y = some (magnitude b) ↔ InRoundTrip b y.
Cox's Short computes its dmin and dmax from these two midpoints.
-/
import Uscale.Spec

namespace Uscale

/-- b is a power of two whose lower neighbour is half as far away as its upper one: the
fraction field is 0 and the exponent field is at least 2. At the smallest normal, 2^−1022,
the neighbour below is the largest subnormal, at the same spacing, so it is not skewed. -/
def isSkewed (b : ℕ) : Bool := fracField b == 0 && 2 ≤ expField b

/-- The midpoint between the double b and the next double below it. -/
def lowerMid (b : ℕ) : ℚ :=
  if isSkewed b then ((mant b : ℚ) - 1 / 4) * 2 ^ expo b else ((mant b : ℚ) - 1 / 2) * 2 ^ expo b

/-- The midpoint between b and the next double above it. Above DBL_MAX, this is
2^1024 − 2^970, the point from which rnd₆₄ returns infinity. -/
def upperMid (b : ℕ) : ℚ := ((mant b : ℚ) + 1 / 2) * 2 ^ expo b

/-- y lies in b's round trip interval: between the two midpoints, and on them only when
mant b is even, since a tie goes to the even significand. -/
def InRoundTrip (b : ℕ) (y : ℚ) : Prop :=
  if mant b % 2 = 0 then lowerMid b ≤ y ∧ y ≤ upperMid b else lowerMid b < y ∧ y < upperMid b

end Uscale
