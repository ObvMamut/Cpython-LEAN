/-
The word-level twins of the C printers (c/uscale.c), and the router twins built on them.

`short_digits` and `fixed_width` are Cox's Short and FixedWidth exactly as the C computes them:
unpack64, the fixed-point logarithms, prescale and the optimized 64-bit uscale, the unrounded
methods and trimZeros. Their exact-level counterparts are `short_q` (Short.lean) and
`fixed_width_q` (Fixed.lean), which replace uscale by its exact value uscaleQ. The glue
theorems that the word-level and exact-level versions agree live in TwinsProof.lean.

The router `dtoa` sends mode 2 to `dtoa_mode2` (Router23.lean) with `fixed_width`, and mode 3
to `dtoa_mode3_fast` (Mode3Fast.lean), which needs neither FixedWidth nor the decimal
exponent and is proven there directly.
-/
import Uscale.Fast
import Uscale.Logs
import Uscale.Unpack
import Uscale.UnroundedOps
import Uscale.Router
import Uscale.Router23
import Uscale.Mode3Fast

namespace Uscale

/-- Lean twin of `short_digits` (c/uscale.c): Cox's Short on a positive finite pattern b.
Returns (d, k) meaning d · 10^k, with no trailing zero in d. -/
def short_digits (b : ℕ) : ℕ × ℤ :=
  let m := (unpack64 b).1
  let e := (unpack64 b).2
  let minExp : ℤ := -1085
  let skew : Bool := m == 2 ^ 63 && decide (minExp < e)
  -- z: extra zero bits at the bottom of m; 11 for a 53-bit significand
  let z : ℕ := if skew then 11 else if e < minExp then 11 + (minExp - e).toNat else 11
  let p : ℤ := if skew then -skewed (e + z) else -log10_pow2 (e + z)
  -- min = m − ¼ · 2^z or m − ½ · 2^z, max = m + ½ · 2^z
  let mn : ℕ := if skew then m - 2 ^ (z - 2) else m - 2 ^ (z - 1)
  let mx : ℕ := m + 2 ^ (z - 1)
  let odd : ℕ := (m >>> z) &&& 1
  let pre := prescale e p (log2_pow10 p)
  let dmin := u_ceil (u_nudge (uscale mn pre) odd)
  let dmax := u_floor (u_nudge (uscale mx pre) (-(odd : ℤ)))
  if dmin ≤ dmax / 10 * 10 then trim_zeros (dmax / 10) (-(p - 1))
  else if dmin < dmax then (u_round (uscale m pre), -p)
  else (dmin, -p)

/-- Lean twin of `fixed_width` (c/uscale.c): Cox's FixedWidth, n significant digits of the
positive finite pattern b, 1 ≤ n ≤ 18. Returns (d, k) meaning d · 10^k with exactly n
digits in d. -/
def fixed_width (b : ℕ) (n : ℕ) : ℕ × ℤ :=
  let m := (unpack64 b).1
  let e := (unpack64 b).2
  let p : ℤ := n - 1 - log10_pow2 (e + 63)
  let u := uscale m (prescale e p (log2_pow10 p))
  let d := u_round u
  if 10 ^ n ≤ d then (u_round (u_div u 10), -(p - 1)) else (d, -p)

/-- Lean twin of `_Py_dg_dtoa` as the router patch makes it, for modes 0, 2 and 3. -/
def dtoa (b : ℕ) (mode : ℕ) (nd : ℤ) : DtoaOut :=
  if mode = 2 then dtoa_mode2 fixed_width b nd
  else if mode = 3 then dtoa_mode3_fast b nd
  else dtoa_mode0 short_digits b

end Uscale
