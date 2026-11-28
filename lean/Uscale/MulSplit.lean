/-
The algebra behind `uscale_mul64_portable` in c/uscale_mul.h, the 64 x 64 -> 128-bit multiply
from four 32 x 32 -> 64 partial products, which builds without `unsigned __int128`, `_umul128`
or `__umulh` (D-38).

The C itself is checked by CBMC (`tools/cbmc_check.sh`, check `mul`): for every pair of uint64
a and b, no addition or multiplication in it wraps, and the hi and lo it returns are the high
and low words of the 128-bit sum

  p11 * 2^64 + p01 * 2^32 + p10 * 2^32 + p00,

where p_ij = a_i * b_j and a1, a0 (b1, b0) are the high and low 32 bits of a (b). That the sum
is the product a * b is the identity below: ring algebra, not C, so it is proven here rather
than left to the SAT solver, for which multiplier equivalence is hard. Together, the two make
`uscale_mul64_portable` return (a * b / 2^64, a * b % 2^64), its twin `uscale_mul64`
(Fast.lean), for all inputs.

Relies on: `uscale_mul64` (Fast.lean) and `Nat.div_add_mod`. No `native_decide`.
-/
import Uscale.Fast

namespace Uscale

/-- The split of a product into 32-bit halves, as `uscale_mul64_portable` forms it. -/
theorem mul64_split (a b : ℕ) :
    a * b = (a / 2 ^ 32) * (b / 2 ^ 32) * 2 ^ 64
      + (a % 2 ^ 32) * (b / 2 ^ 32) * 2 ^ 32
      + (a / 2 ^ 32) * (b % 2 ^ 32) * 2 ^ 32
      + (a % 2 ^ 32) * (b % 2 ^ 32) := by
  conv_lhs => rw [← Nat.div_add_mod a (2 ^ 32), ← Nat.div_add_mod b (2 ^ 32)]
  ring

/-- `mul64_split` read as `uscale_mul64`'s two words: the high word of the sum is
`a * b / 2^64` and the low word `a * b % 2^64`. -/
theorem mul64_split_words (a b : ℕ) :
    let s := (a / 2 ^ 32) * (b / 2 ^ 32) * 2 ^ 64
      + (a % 2 ^ 32) * (b / 2 ^ 32) * 2 ^ 32
      + (a / 2 ^ 32) * (b % 2 ^ 32) * 2 ^ 32
      + (a % 2 ^ 32) * (b % 2 ^ 32)
    (s / 2 ^ 64, s % 2 ^ 64) = uscale_mul64 a b := by
  simp only [uscale_mul64, ← mul64_split]

/-- A worked case: (2^64 - 1)^2 = (2^64 - 2) * 2^64 + 1. -/
example : uscale_mul64 (2 ^ 64 - 1) (2 ^ 64 - 1) = (2 ^ 64 - 2, 1) := by decide +kernel

end Uscale
