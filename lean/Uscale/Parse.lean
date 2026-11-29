/-
Parsing, for `_Py_dg_strtod`'s inputs of 16 to 19 significant digits (D-39).

`parse_digits` is the word-level twin of `uscale_strtod_digits` (c/uscale.c, section 13),
Cox's optimized `Parse`: given a decimal d · 10^p with 1 ≤ d < 2^64, it picks e so that
z = d · 2^e · 10^p lies in [2^52, 2^54), capped at e = 1074 for a subnormal, computes the
unrounded ⟨z⟩ with the fast `uscale`, shifts one more bit out when ⟨z⟩ rounds to 2^53 or more,
and rounds to the 53-bit significand. It returns the binary64 pattern, or `none` where the C
returns −1 and leaves the input to dtoa.c's own code: p outside the table [−308, 341], a shift
above 63, and results that round to 0 or to infinity (dtoa.c sets errno and the sign of zero
itself). It also declines if the significand rounds to 2^53 after the shift.

The C writes `m & (2^52 − 1) | (1075 − e) << 52`; the bits are disjoint, so here it is a sum.

Relies on: `uscale`, `prescale` (Fast.lean), `log2_pow10` (Logs.lean), `u_round`
(UnroundedOps.lean). No `native_decide`.
-/
import Uscale.Fast
import Uscale.Logs
import Uscale.UnroundedOps

namespace Uscale

/-- Lean twin of `uscale_strtod_digits` (c/uscale.c): the binary64 pattern nearest
d · 10^p, or `none` where the C declines. For d < 2^64, as the C's uint64_t. -/
def parse_digits (d : ℕ) (p : ℤ) : Option ℕ :=
  if d = 0 ∨ p < -308 ∨ 341 < p then none else
  let b : ℕ := Nat.size d
  let lp := log2_pow10 p
  let e : ℤ := min (53 - (b : ℤ) - lp) 1074
  let c := prescale (e - (64 - (b : ℤ))) p lp
  if 63 < c.s then none else
  let u := uscale (d <<< (64 - b)) c
  -- ⟨z⟩ ≥ 2^55 − 2, the least unrounded number that rounds to 2^53
  let sh : ℕ := if 2 ^ 55 - 2 ≤ u then 1 else 0
  let u' := (u >>> sh) ||| (u &&& 1)
  let e' : ℤ := e - sh
  let m := u_round u'
  if m = 0 ∨ 2 ^ 53 ≤ m then none
  else if m < 2 ^ 52 then some m
  else if 2047 ≤ 1075 - e' then none
  else some (m % 2 ^ 52 + (1075 - e').toNat * 2 ^ 52)

/-- The twin of `uscale_strtod_trunc` (c/uscale.c, section 13), for an input of more than 19
significant digits cut to its first 19, d: its value lies in [d · 10^p, (d + 1) · 10^p].
Parse both ends; when they give the same double, so does every value between them. Declines
when either end declines, when they differ, and when d + 1 does not fit 64 bits. -/
def parse_trunc (d : ℕ) (p : ℤ) : Option ℕ :=
  if 2 ^ 64 ≤ d + 1 then none else
  match parse_digits d p, parse_digits (d + 1) p with
  | some a, some b => if a = b then some a else none
  | _, _ => none

end Uscale
