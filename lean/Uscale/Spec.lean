/-
The main statements (CLAUDE.md rule 1, docs/PROOF.md#main-statements).

  CLAUDE'S DRAFT. The owner has not reviewed this file yet (D-15). Until then, treat every
  statement below as unreviewed. A change to a statement is recorded in docs/DECISIONS.md.

What the file defines, in order:
1. binary64, read from its 64-bit pattern.
2. rnd₆₄, IEEE 754 round to nearest, ties to even, which is what a correct parser does.
3. `IsShortest`, the mode 0 contract: the shortest decimal that reads back as x, the closest
   of those, ties to the even last digit.
4. Correct rounding at a decimal place, ties to even, which modes 2 and 3 need.
5. `_Py_dg_dtoa`'s output encoding and its contract in modes 0, 2 and 3, for every 64-bit
   pattern (docs/SPEC.md, SPEC_01 to SPEC_04).
6. The statements to prove, as predicates on a Lean implementation:
   - `ShortCorrect`, proven as `short_correct` (Cox's Short);
   - `FixedCorrect`, proven as `fixed_correct` (Cox's FixedWidth);
   - `DtoaMode0Correct`, `DtoaMode2Correct` and `DtoaMode3Correct`, proven as
     `dtoa_mode0_correct` and so on (the router);
   - `ParseCorrect`, proven as `parse_digits_correct` (Cox's Parse, for `_Py_dg_strtod`'s
     inputs of at most 19 significant digits, D-39);
   - `ParseTruncCorrect`, proven as `parse_trunc_correct` (inputs of more than 19 significant
     digits, cut to their first 19, D-43).

The definitions of sections 1, 2, 4 and the encoding are computable. `IsShortest` and
`Encodes` quantify over all decimals, so they cannot be evaluated directly. SpecRef.lean
defines a computable reference for each mode and proves it is the one output the statement
allows (`mode0Spec_iff`, `mode2Spec_iff`, `mode3Spec_iff`). tools/SpecCheck.lean compares
that reference with CPython's own `_Py_dg_dtoa`.

What this does not say. These are covered by testing only, not by any statement here:
- anything about the C, which is tied to the Lean twins by structure and testing (README.md);
- the C interface: the NUL terminator, `*rve` (set to the end of the digits), allocation
  through `rv_alloc` and freeing with `_Py_dg_freedtoa` (SPEC_05), and the NULL return when
  memory runs out. Gay's code can need about 2 GiB in modes 2 and 3 when ndigits is near
  INT_MAX, so it can return NULL there; the statements say digits come back;
- modes other than 0, 2 and 3, which CPython does not use (docs/SPEC.md);
- for parsing, everything but the digits' value: the syntax `_Py_dg_strtod` accepts, the
  sign, errno, and the results that round to 0 or to infinity, all of which stay with Gay's
  code. Nor that the input's value lies between d · 10^p and (d + 1) · 10^p when the router
  cuts it to its first 19 digits d: that is the router's arithmetic. `ParseCorrect` and
  `ParseTruncCorrect` say that an answer is right, not how often the parser answers;
- the floating-point environment. Gay's code assumes round to nearest and 53-bit precision,
  which the callers set with `_Py_SET_53BIT_PRECISION`. The new C uses no floating point
  after reading the bits.
-/
import Mathlib

namespace Uscale

/-! ## 1. binary64

A double is a 64-bit pattern b: a sign bit, an 11-bit biased exponent field and a 52-bit
fraction field (IEEE 754-2019, 3.4). The patterns of interest satisfy b < 2^64. -/

/-- The sign bit, bit 63. -/
def signBit (b : ℕ) : Bool := b / 2 ^ 63 % 2 == 1

/-- The biased exponent field, bits 52 to 62. 2047 means infinity or NaN. -/
def expField (b : ℕ) : ℕ := b / 2 ^ 52 % 2 ^ 11

/-- The fraction field, bits 0 to 51. -/
def fracField (b : ℕ) : ℕ := b % 2 ^ 52

/-- The significand of a finite pattern: the fraction field, plus the implicit leading bit
2^52 unless the pattern is subnormal or zero. -/
def mant (b : ℕ) : ℕ := if expField b = 0 then fracField b else 2 ^ 52 + fracField b

/-- The exponent of a finite pattern, so that its magnitude is `mant b * 2 ^ expo b`. -/
def expo (b : ℕ) : ℤ := if expField b = 0 then -1074 else (expField b : ℤ) - 1075

/-- The magnitude |x| of a finite pattern, exactly. -/
def magnitude (b : ℕ) : ℚ := mant b * 2 ^ expo b

/-! ## 2. rnd₆₄: reading a decimal back

`rnd64 y` is what a correctly rounding parser, such as `_Py_dg_strtod`, does with an exact
value y ≥ 0: it returns the magnitude of the double nearest y, ties to the even significand,
or `none` when y rounds to infinity. -/

/-- Round to the nearest integer, ties to even. -/
def roundHalfEven (r : ℚ) : ℤ :=
  if r - ⌊r⌋ < 1 / 2 then ⌊r⌋
  else if 1 / 2 < r - ⌊r⌋ then ⌊r⌋ + 1
  else if ⌊r⌋ % 2 = 0 then ⌊r⌋ else ⌊r⌋ + 1

/-- The spacing of doubles at y > 0 is 2 ^ quantumExp y: 2^(e − 52) in the binade
[2^e, 2^(e+1)), and 2^−1074 below 2^−1022, where the subnormals are. -/
def quantumExp (y : ℚ) : ℤ := max (-1074) (Int.log 2 y - 52)

/-- rnd₆₄(y) for y ≥ 0. The doubles near y are the integer multiples of 2^q, q = quantumExp y,
so the nearest is y / 2^q rounded to an integer, ties to even, times 2^q. A result of 2^1024
or more is infinity, as in IEEE 754 round to nearest: DBL_MAX has an odd significand, so the
midpoint 2^1024 − 2^970 above it rounds up.

Only for y ≥ 0: on negative y it is not IEEE rounding (rnd64 (−2^−60) = some 0). Every use
in this file is on d · 10^k ≥ 0. -/
def rnd64 (y : ℚ) : Option ℚ :=
  let q := quantumExp y
  let n := roundHalfEven (y / 2 ^ q)
  if (n : ℚ) * 2 ^ q < 2 ^ 1024 then some (n * 2 ^ q) else none

/-! ## 3. Mode 0: the shortest decimal that round trips -/

/-- The number of decimal digits of d. 0 has none. -/
def ndigits (d : ℕ) : ℕ := (Nat.digits 10 d).length

/-- `d * 10 ^ k` is what mode 0 must return for the positive double v (SPEC_01):
- it reads back as v;
- no decimal with fewer digits reads back as v;
- no decimal with as many digits that reads back as v is closer to v;
- if another such decimal is equally close, d is the even one.
d has no trailing zero, so d and k are determined by the value d · 10^k. -/
structure IsShortest (v : ℚ) (d : ℕ) (k : ℤ) : Prop where
  no_trailing_zero : d % 10 ≠ 0
  round_trips : rnd64 (d * 10 ^ k) = some v
  shortest : ∀ (d' : ℕ) (k' : ℤ), rnd64 (d' * 10 ^ k') = some v → ndigits d ≤ ndigits d'
  closest : ∀ (d' : ℕ) (k' : ℤ), rnd64 (d' * 10 ^ k') = some v → ndigits d' = ndigits d →
    |(d : ℚ) * 10 ^ k - v| ≤ |(d' : ℚ) * 10 ^ k' - v|
  tie_even : ∀ (d' : ℕ) (k' : ℤ), rnd64 (d' * 10 ^ k') = some v → ndigits d' = ndigits d →
    |(d' : ℚ) * 10 ^ k' - v| = |(d : ℚ) * 10 ^ k - v| → (d' : ℚ) * 10 ^ k' ≠ d * 10 ^ k →
    d % 2 = 0

/-! ## 4. Modes 2 and 3: correct rounding at a decimal place -/

/-- v rounded to a multiple of 10^k, ties to even, counted in units of 10^k. -/
def roundAt (v : ℚ) (k : ℤ) : ℤ := roundHalfEven (v / 10 ^ k)

/-- The place value 10^k of the n-th significant digit of v > 0: 10^j ≤ v < 10^(j+1) with
j = Int.log 10 v, and k = j + 1 − n. -/
def sigPlace (v : ℚ) (n : ℤ) : ℤ := Int.log 10 v + 1 - n

/-! ## 5. `_Py_dg_dtoa`'s output, and its contract in modes 0, 2 and 3 -/

/-- What `_Py_dg_dtoa(x, mode, ndigits, &decpt, &sign, &rve)` returns: the digit string,
`decpt` and `sign` (docs/SPEC.md#contract). For a finite nonzero result, the value is
0.d₁d₂…dₙ × 10^decpt. The C also sets `*rve` to the end of the string, so the callers read
the length from it; that is not modelled here (see the header). -/
structure DtoaOut where
  digits : String
  decpt : ℤ
  sign : Bool
deriving DecidableEq, Repr

/-- The decimal digits of d in ASCII, most significant first. -/
def digitString (d : ℕ) : String :=
  String.ofList ((Nat.digits 10 d).reverse.map fun i => Char.ofNat (48 + i))

/-- `out` encodes the decimal y > 0 with sign s: y = d · 10^k, where d has no trailing zero,
the digits are those of d, and decpt = k + ndigits d. -/
def Encodes (s : Bool) (y : ℚ) (out : DtoaOut) : Prop :=
  ∃ (d : ℕ) (k : ℤ), d % 10 ≠ 0 ∧ y = d * 10 ^ k ∧ out = ⟨digitString d, k + ndigits d, s⟩

/-- Infinity, NaN and zero, which every mode returns before it looks at ndigits
(dtoa.c:2251–2272). The sign is the sign bit, for NaN and zero too. -/
def specialOut (b : ℕ) : Option DtoaOut :=
  if expField b = 2047 then
    some ⟨if fracField b = 0 then "Infinity" else "NaN", 9999, signBit b⟩
  else if mant b = 0 then some ⟨"0", 1, signBit b⟩
  else none

/-- SPEC_01, mode 0. ndigits is ignored. -/
def Mode0Spec (b : ℕ) (out : DtoaOut) : Prop :=
  match specialOut b with
  | some o => out = o
  | none => ∃ (d : ℕ) (k : ℤ), IsShortest (magnitude b) d k ∧
      out = ⟨digitString d, k + ndigits d, signBit b⟩

/-- SPEC_02, mode 2, with nd the ndigits argument: max(1, nd) significant digits, correctly rounded, ties to even,
trailing zeros removed. A carry to the next power of ten is one digit, "1". -/
def Mode2Spec (b : ℕ) (nd : ℤ) (out : DtoaOut) : Prop :=
  match specialOut b with
  | some o => out = o
  | none =>
    let k := sigPlace (magnitude b) (max 1 nd)
    Encodes (signBit b) (roundAt (magnitude b) k * 10 ^ k) out

/-- In modes 3 and 5, dtoa clamps ndigits to ±(INT_MAX − 1024) (dtoa.c:2380–2388).
This assumes a 32-bit C `int`, INT_MAX = 2^31 − 1, as in every data model CPython builds
for (ILP32, LP64, LLP64). The router statements below assume the same. -/
def clampNdigits (nd : ℤ) : ℤ := max (-(2 ^ 31 - 1 - 1024)) (min (2 ^ 31 - 1 - 1024) nd)

/-- SPEC_03 and SPEC_04, mode 3, with nd the ndigits argument: rounded to nd places after
the point (before it, if nd < 0), ties to even, trailing zeros removed. If that rounds to 0,
the digits are empty and decpt = −clampNdigits nd, which is −nd unless
|nd| > INT_MAX − 1024. -/
def Mode3Spec (b : ℕ) (nd : ℤ) (out : DtoaOut) : Prop :=
  match specialOut b with
  | some o => out = o
  | none =>
    let k := -clampNdigits nd
    if roundAt (magnitude b) k = 0 then out = ⟨"", k, signBit b⟩
    else Encodes (signBit b) (roundAt (magnitude b) k * 10 ^ k) out

/-! ## 6. The statements to prove

Each takes the Lean implementation as an argument, so the statement is fixed before the
implementation exists. The theorems in the theorem map (docs/PROOF.md#theorem-map) prove
them for the Lean twins of the C. Patterns b < 2^63 are the nonnegative doubles. -/

/-- Cox's Short, on a positive finite double, returns (d, k) with `IsShortest`. -/
def ShortCorrect (short : ℕ → ℕ × ℤ) : Prop :=
  ∀ b, b < 2 ^ 63 → expField b < 2047 → 0 < mant b →
    IsShortest (magnitude b) (short b).1 (short b).2

/-- Cox's FixedWidth, on a positive finite double and 1 ≤ n ≤ 18, returns (d, k) where d has
exactly n digits and d · 10^k is the double correctly rounded to n significant digits. -/
def FixedCorrect (fixed : ℕ → ℕ → ℕ × ℤ) : Prop :=
  ∀ b, b < 2 ^ 63 → expField b < 2047 → 0 < mant b → ∀ n : ℕ, 1 ≤ n → n ≤ 18 →
    10 ^ (n - 1) ≤ (fixed b n).1 ∧ (fixed b n).1 < 10 ^ n ∧
    ((fixed b n).1 : ℚ) * 10 ^ (fixed b n).2 =
      roundAt (magnitude b) (sigPlace (magnitude b) n) * 10 ^ sigPlace (magnitude b) n

/-- The router, `dtoa b mode ndigits`, meets SPEC_01 in mode 0, for every 64-bit pattern. -/
def DtoaMode0Correct (dtoa : ℕ → ℕ → ℤ → DtoaOut) : Prop :=
  ∀ b, b < 2 ^ 64 → ∀ nd : ℤ, Mode0Spec b (dtoa b 0 nd)

/-- The router meets SPEC_02 in mode 2, for every pattern and every 32-bit C `int` ndigits. -/
def DtoaMode2Correct (dtoa : ℕ → ℕ → ℤ → DtoaOut) : Prop :=
  ∀ b, b < 2 ^ 64 → ∀ nd : ℤ, -2 ^ 31 ≤ nd → nd < 2 ^ 31 → Mode2Spec b nd (dtoa b 2 nd)

/-- The router meets SPEC_03 and SPEC_04 in mode 3, for every pattern and every 32-bit C
`int` ndigits. -/
def DtoaMode3Correct (dtoa : ℕ → ℕ → ℤ → DtoaOut) : Prop :=
  ∀ b, b < 2 ^ 64 → ∀ nd : ℤ, -2 ^ 31 ≤ nd → nd < 2 ^ 31 → Mode3Spec b nd (dtoa b 3 nd)

/-- Cox's Parse, on a decimal d · 10^p with 1 ≤ d < 2^64 (every 19-digit d, as a C uint64_t),
either declines (`none`: `_Py_dg_strtod` then runs its own code) or returns the pattern of the
positive finite double nearest d · 10^p, ties to even: rnd₆₄ of the exact value. -/
def ParseCorrect (parse : ℕ → ℤ → Option ℕ) : Prop :=
  ∀ d : ℕ, ∀ p : ℤ, ∀ b, 0 < d → d < 2 ^ 64 → parse d p = some b →
    b < 2 ^ 63 ∧ expField b < 2047 ∧ 0 < mant b ∧ rnd64 ((d : ℚ) * 10 ^ p) = some (magnitude b)

/-- Parsing an input of more than 19 significant digits. With d its first 19 digits and p the
exponent that goes with them, the input's value y lies in [d · 10^p, (d + 1) · 10^p]. The
parser, given d and p only, either declines or returns the pattern of a positive finite double
that is rnd₆₄ of every y in that interval, so of the input's value whatever its other digits. -/
def ParseTruncCorrect (parse : ℕ → ℤ → Option ℕ) : Prop :=
  ∀ d : ℕ, ∀ p : ℤ, ∀ b, ∀ y : ℚ, 0 < d → d < 2 ^ 64 → parse d p = some b →
    (d : ℚ) * 10 ^ p ≤ y → y ≤ ((d : ℚ) + 1) * 10 ^ p →
    b < 2 ^ 63 ∧ expField b < 2047 ∧ 0 < mant b ∧ rnd64 y = some (magnitude b)

end Uscale
