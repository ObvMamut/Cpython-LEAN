/-
The buffer sizes the C relies on (c/uscale.h), proven about the router twin `dtoa`.

c/uscale.h writes mode 0's digits into USCALE_SHORT_BUFSIZE = 18 bytes (at most 17 digits and
a NUL), modes 2 and 3's into USCALE_FIXED_BUFSIZE = 768 bytes (at most 767 digits and a NUL),
and returns decpt in a C int.

What this file proves:
* `isShortest_ndigits_le`: the shortest decimal that reads back as a positive finite double
  has at most 17 digits. This is about the spec, `IsShortest`, so it holds for any correct
  shortest printer;
* `short_digits_lt`, `short_digits_ndigits_le`: hence the twin `short_digits` returns
  d < 10^17, on every positive finite pattern;
* `roundAt_digits_lt`: a correctly rounded value of a positive finite double, at any decimal
  place, written as d · 10^k with no trailing zero, has d < 10^767;
* `mode0Spec_bounds`, `mode2Spec_bounds`, `mode3Spec_bounds`: any output that meets SPEC_01,
  SPEC_02 or SPEC_03/04 has at most 17 (resp. 767) digits and |decpt| < 2^31; when the
  output is a nonzero finite decimal, −323 ≤ decpt ≤ 309 (`isShortest_bounds`,
  `encodes_roundAt_bounds`);
* `dtoa_mode0_digits_length`, `dtoa_mode2_digits_length`, `dtoa_mode3_digits_length`,
  `dtoa_decpt_lt`: the same for the router twin, through `dtoa_mode0_correct` and so on.

How.
* 17 digits: with j = ⌊log₁₀ v⌋, v rounded at 10^(j − 16) is within ½ · 10^(j − 16) ≤
  ½ · v / 10^16 of v, which is less than the distance from v to either midpoint (2^53 < 10^16),
  so it reads back as v (`rnd64_eq_some_iff`). It has at most 17 digits, or is 10^(j + 1) after
  a carry.
* 767 digits: write v = m · 2^q and N = max(0, −q). Then v · 10^N is an integer, below
  2^53 · 5^1074, and so is y · 10^N for y = v rounded at any place: at a place k < −N the
  rounding is exact. As y = d · 10^k with no trailing zero, k ≥ −N, so d ≤ y · 10^N ≤ 2v · 10^N
  < 2^54 · 5^1074 < 10^767.
* decpt: decpt = k + ndigits d is the e with 10^(e − 1) ≤ y < 10^e, and the outputs lie in
  [2^−1075, 2^1025]: between the midpoints in mode 0, within a factor 2 of v in modes 2 and 3.
  Mode 3's empty result has decpt = −clampNdigits nd; the specials have 9999 or 1.

The 767 is attained: `dtoa 0x000fffffffffffff 3 1100` has 767 digits (evaluated, not proven).

What this does not say: anything about the C itself (README.md).
-/
import Uscale.TwinsProof

namespace Uscale

/-! ## Digit strings -/

theorem digitString_length (d : ℕ) : (digitString d).length = ndigits d := by
  simp [digitString, ndigits, String.length_ofList]

/-- decpt = k + ndigits d is the exponent e with 10^(e − 1) ≤ d · 10^k < 10^e. -/
theorem zpow_decpt_bounds {d : ℕ} (hd : d ≠ 0) (k : ℤ) :
    (10 : ℚ) ^ (k + ndigits d - 1) ≤ d * 10 ^ k ∧ (d : ℚ) * 10 ^ k < 10 ^ (k + ndigits d) := by
  obtain ⟨h1, h2, h3⟩ := ndigits_bounds hd
  have hk : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) _
  have e1 : (10 : ℚ) ^ (k + ndigits d - 1) = 10 ^ k * ((10 ^ (ndigits d - 1) : ℕ) : ℚ) := by
    rw [show k + (ndigits d : ℤ) - 1 = k + ((ndigits d - 1 : ℕ) : ℤ) by omega,
      zpow_add₀ (by norm_num), zpow_natCast]
    push_cast; ring
  have e2 : (10 : ℚ) ^ (k + ndigits d) = 10 ^ k * ((10 ^ ndigits d : ℕ) : ℚ) := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    push_cast; ring
  have c2 : ((10 ^ (ndigits d - 1) : ℕ) : ℚ) ≤ d := by exact_mod_cast h2
  have c3 : (d : ℚ) < ((10 ^ ndigits d : ℕ) : ℚ) := by exact_mod_cast h3
  rw [e1, e2]
  constructor <;> nlinarith

/-- A nonzero decimal between 2^−1075 and 2^1025 has decpt in [−323, 309]. -/
theorem decpt_range {d : ℕ} {k : ℤ} (hd : d ≠ 0) (h1 : (2 : ℚ) ^ (-1075 : ℤ) ≤ d * 10 ^ k)
    (h2 : (d : ℚ) * 10 ^ k ≤ 2 ^ (1025 : ℤ)) :
    -323 ≤ k + ndigits d ∧ k + ndigits d ≤ 309 := by
  obtain ⟨a1, a2⟩ := zpow_decpt_bounds hd k
  have c1 : (10 : ℚ) ^ (-324 : ℤ) < 2 ^ (-1075 : ℤ) := by
    rw [zpow_neg, zpow_neg, inv_lt_inv₀ (by positivity) (by positivity)]
    have : (2 : ℕ) ^ 1075 < 10 ^ 324 := by decide +kernel
    exact_mod_cast this
  have c2 : (2 : ℚ) ^ (1025 : ℤ) < 10 ^ (309 : ℤ) := by
    have : (2 : ℕ) ^ 1025 < 10 ^ 309 := by decide +kernel
    exact_mod_cast this
  constructor
  · by_contra h
    have : (10 : ℚ) ^ (k + ndigits d) ≤ 10 ^ (-324 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  · by_contra h
    have : (10 : ℚ) ^ (309 : ℤ) ≤ 10 ^ (k + ndigits d - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ ((this.trans (a1.trans h2)).trans_lt c2)

/-! ## Facts about a positive finite double -/

theorem two_zpow_expo_bounds (b : ℕ) (hE : expField b < 2047) :
    (2 : ℚ) ^ (-1074 : ℤ) ≤ 2 ^ expo b ∧ (2 : ℚ) ^ expo b ≤ 2 ^ (971 : ℤ) :=
  ⟨zpow_le_zpow_right₀ (by norm_num) (neg1074_le_expo b),
    zpow_le_zpow_right₀ (by norm_num) (expo_le hE)⟩

theorem two_zpow_neg1075 : (2 : ℚ) ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) / 2 := by
  rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]
  ring

theorem two_zpow_1025 : (2 : ℚ) ^ (1025 : ℤ) = 2 ^ 54 * 2 ^ (971 : ℤ) := by
  rw [show (1025 : ℤ) = 54 + 971 by norm_num, zpow_add₀ (by norm_num)]
  norm_num

/-- A positive finite double lies in [2^−1074, 2^1024). -/
theorem magnitude_bounds {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    (2 : ℚ) ^ (-1074 : ℤ) ≤ magnitude b ∧ magnitude b < 2 ^ (1024 : ℤ) := by
  obtain ⟨h1, -⟩ := two_zpow_expo_bounds b hE
  have hm' : (1 : ℚ) ≤ mant b := by exact_mod_cast hm
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  refine ⟨?_, ?_⟩
  · unfold magnitude; nlinarith
  · have := magnitude_lt_two_pow_1024 hE
    rw [← zpow_natCast] at this
    exact_mod_cast this

/-- The round trip interval lies in [2^−1075, 2^1024]. -/
theorem roundTrip_bounds {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    (2 : ℚ) ^ (-1075 : ℤ) ≤ lowerMid b ∧ upperMid b ≤ 2 ^ (1025 : ℤ) := by
  obtain ⟨h1, h2⟩ := two_zpow_expo_bounds b hE
  have hm' : (1 : ℚ) ≤ mant b := by exact_mod_cast hm
  have hm53 : (mant b : ℚ) + 1 ≤ 2 ^ 53 := by
    have : mant b + 1 ≤ 2 ^ 53 := mant_lt b
    exact_mod_cast this
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  have hw : (0 : ℚ) < 2 ^ (971 : ℤ) := zpow_pos (by norm_num) _
  rw [two_zpow_neg1075, two_zpow_1025]
  refine ⟨?_, ?_⟩
  · unfold lowerMid
    split_ifs <;> nlinarith
  · unfold upperMid
    calc ((mant b : ℚ) + 1 / 2) * 2 ^ expo b ≤ 2 ^ 53 * 2 ^ expo b :=
          mul_le_mul_of_nonneg_right (by linarith) hu.le
      _ ≤ 2 ^ 53 * 2 ^ (971 : ℤ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2 ^ 54 * 2 ^ (971 : ℤ) := mul_le_mul_of_nonneg_right (by norm_num) hw.le

/-! ## Mode 0: at most 17 digits -/

/-- **The shortest decimal that reads back as a positive finite double has at most 17
digits.** v rounded at 10^(j − 16), j = ⌊log₁₀ v⌋, reads back as v. -/
theorem isShortest_ndigits_le {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) {d : ℕ}
    {k : ℤ} (h : IsShortest (magnitude b) d k) : ndigits d ≤ 17 := by
  set v := magnitude b with hv
  have hv0 : 0 < v := magnitude_pos hm
  set K := Int.log 10 v - 16 with hKdef
  set t : ℚ := 10 ^ K with ht
  have ht0 : 0 < t := zpow_pos (by norm_num) _
  set u : ℚ := 2 ^ expo b with hu
  have hu0 : 0 < u := zpow_pos (by norm_num) _
  -- 10^16 · t ≤ v < 10^17 · t
  have hj1 : 10 ^ 16 * t ≤ v := by
    have := zpow_log_le hv0
    rw [show Int.log 10 v = K + 16 by omega, zpow_add₀ (by norm_num)] at this
    rw [ht]; norm_num at this ⊢; linarith
  have hj2 : v < 10 ^ 17 * t := by
    have := lt_zpow_log_succ v
    rw [show Int.log 10 v + 1 = K + 17 by omega, zpow_add₀ (by norm_num)] at this
    rw [ht]; norm_num at this ⊢; linarith
  -- R = v rounded at 10^K, within t / 2 of v
  set R := roundAt v K with hR
  obtain ⟨r1, r2⟩ := roundHalfEven_bounds (v / t)
  have hvt : v / t * t = v := div_mul_cancel₀ v ht0.ne'
  have hR1 : (R : ℚ) * t ≤ v + t / 2 := by
    have := mul_le_mul_of_nonneg_right r2 ht0.le
    rw [add_mul, hvt] at this
    unfold R roundAt; rw [← ht]; linarith
  have hR2 : v - t / 2 ≤ (R : ℚ) * t := by
    have := mul_le_mul_of_nonneg_right r1 ht0.le
    rw [sub_mul, hvt] at this
    unfold R roundAt; rw [← ht]; linarith
  have hR17 : R ≤ 10 ^ 17 := by
    have : (R : ℚ) < 10 ^ 17 + 1 := by
      by_contra hc
      have hc := not_lt.mp hc
      nlinarith
    have : R < 10 ^ 17 + 1 := by exact_mod_cast this
    omega
  have hR0 : 0 ≤ R := by
    have : (0 : ℚ) ≤ R := by
      by_contra hc
      have hc := not_le.mp hc
      nlinarith
    exact_mod_cast this
  -- R · 10^K lies strictly between the midpoints
  have hv53 : v < 2 ^ 53 * u := by
    have := magnitude_lt_two_zpow b
    rw [zpow_add₀ (by norm_num)] at this
    rw [hu]; norm_num at this ⊢; linarith
  have hup : upperMid b = v + u / 2 := by
    rw [hv, hu]; unfold upperMid magnitude; ring
  have hin : lowerMid b < R * t ∧ (R : ℚ) * t < upperMid b := by
    by_cases hsk : isSkewed b = true
    · have hvs : v = 2 ^ 52 * u := by
        rw [hv, hu]; unfold magnitude; rw [mant_of_isSkewed hsk]; push_cast; ring
      have hlow : lowerMid b = v - u / 4 := by
        rw [lowerMid_of_isSkewed hsk, hvs, hu]; ring
      rw [hlow, hup]
      constructor <;> nlinarith
    · have hlow : lowerMid b = v - u / 2 := by
        rw [lowerMid_of_not_isSkewed hsk, hv, hu]; unfold magnitude; ring
      rw [hlow, hup]
      constructor <;> nlinarith
  have hrt : rnd64 ((R : ℚ) * t) = some v := by
    rw [rnd64_eq_some_iff hE hm]
    unfold InRoundTrip
    split_ifs
    · exact ⟨hin.1.le, hin.2.le⟩
    · exact hin
  -- the competitor: R, or 1 · 10^(K + 17) after a carry
  rcases (show R < 10 ^ 17 ∨ R = 10 ^ 17 by omega) with hlt | heq
  · have hc : ((R.toNat : ℕ) : ℚ) = (R : ℚ) := by
      have : ((R.toNat : ℕ) : ℤ) = R := Int.toNat_of_nonneg hR0
      exact_mod_cast this
    have := h.shortest R.toNat K (by rw [hc]; exact hrt)
    refine this.trans ((ndigits_le_iff _ _).mpr ?_)
    have : (R.toNat : ℤ) < 10 ^ 17 := by omega
    exact_mod_cast this
  · have e : ((1 : ℕ) : ℚ) * 10 ^ (K + 17) = (R : ℚ) * t := by
      rw [heq, ht, zpow_add₀ (by norm_num)]; push_cast; ring
    have := h.shortest 1 (K + 17) (by rw [e]; exact hrt)
    exact this.trans (by decide)

/-- The same, with decpt: d < 10^17 and decpt = k + ndigits d ∈ [−323, 309]. -/
theorem isShortest_bounds {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) {d : ℕ}
    {k : ℤ} (h : IsShortest (magnitude b) d k) :
    d < 10 ^ 17 ∧ -323 ≤ k + ndigits d ∧ k + ndigits d ≤ 309 := by
  have hd : d ≠ 0 := fun h0 => h.no_trailing_zero (by simp [h0])
  refine ⟨(ndigits_le_iff _ _).mp (isShortest_ndigits_le hE hm h), ?_⟩
  have hin := ((rnd64_eq_some_iff hE hm _).mp h.round_trips).bounds
  obtain ⟨l1, u1⟩ := roundTrip_bounds hE hm
  exact decpt_range hd (l1.trans hin.1) (hin.2.trans u1)

/-- `short_correct` without the sign bit hypothesis: `short_digits` on every positive finite
pattern. -/
theorem short_digits_isShortest {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    IsShortest (magnitude b) (short_digits b).1 (short_digits b).2 := by
  rw [short_digits_eq hE hm]
  exact short_q_correct hE hm unpack64_normal' (unpack64_subnormal' hm)

/-- **The twin `short_digits` returns d < 10^17**, on every positive finite pattern. -/
theorem short_digits_lt {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    (short_digits b).1 < 10 ^ 17 :=
  (isShortest_bounds hE hm (short_digits_isShortest hE hm)).1

theorem short_digits_ndigits_le {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    ndigits (short_digits b).1 ≤ 17 :=
  isShortest_ndigits_le hE hm (short_digits_isShortest hE hm)

/-! ## Modes 2 and 3: at most 767 digits -/

/-- A value rounded at 10^K that is positive is within a factor 2 of v: 2/3 · v ≤ y ≤ 2v. -/
theorem roundAt_mul_bounds {v : ℚ} (K : ℤ) (hR : 0 < roundAt v K) :
    2 / 3 * v ≤ roundAt v K * 10 ^ K ∧ (roundAt v K : ℚ) * 10 ^ K ≤ 2 * v := by
  have ht0 : (0 : ℚ) < 10 ^ K := zpow_pos (by norm_num) _
  obtain ⟨r1, r2⟩ := roundHalfEven_bounds (v / 10 ^ K)
  have hvt : v / 10 ^ K * 10 ^ K = v := div_mul_cancel₀ v ht0.ne'
  have h1 := mul_le_mul_of_nonneg_right r1 ht0.le
  have h2 := mul_le_mul_of_nonneg_right r2 ht0.le
  rw [sub_mul, hvt] at h1
  rw [add_mul, hvt] at h2
  have hR1 : (1 : ℚ) ≤ roundAt v K := by exact_mod_cast hR
  unfold roundAt at hR1 ⊢
  constructor <;> nlinarith

set_option exponentiation.threshold 1100 in
/-- v · 10^N, N = max(0, −q), is the integer m · 2^(q + N) · 5^N, below 2^53 · 5^1074. -/
theorem magnitude_scaled {b : ℕ} (hE : expField b < 2047) :
    magnitude b * 10 ^ (-expo b).toNat =
        ((mant b * 2 ^ (expo b + (-expo b).toNat).toNat * 5 ^ (-expo b).toNat : ℕ) : ℚ) ∧
      mant b * 2 ^ (expo b + (-expo b).toNat).toNat * 5 ^ (-expo b).toNat < 2 ^ 53 * 5 ^ 1074 := by
  have hq1 := neg1074_le_expo b
  have hq2 := expo_le hE
  have hm53 := mant_lt b
  set q := expo b
  set N := (-q).toNat
  have hqN : (((q + N).toNat : ℕ) : ℤ) = q + N := by omega
  refine ⟨?_, ?_⟩
  · unfold magnitude
    have e10 : (10 : ℚ) ^ N = 2 ^ N * 5 ^ N := by
      rw [show (10 : ℚ) = 2 * 5 by norm_num, mul_pow]
    have e2 : (2 : ℚ) ^ q * 2 ^ N = 2 ^ (q + N).toNat := by
      rw [← zpow_natCast (2 : ℚ) (q + N).toNat, hqN, zpow_add₀ (by norm_num), zpow_natCast]
    rw [e10]
    push_cast
    rw [← e2]
    ring
  · rcases le_or_gt 0 q with hq | hq
    · have hN : N = 0 := by omega
      simp only [hN, pow_zero, mul_one, Nat.cast_zero, add_zero]
      have h1 : 2 ^ q.toNat ≤ 2 ^ 971 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (2 : ℕ) ^ 53 * 2 ^ 971 ≤ 2 ^ 53 * 5 ^ 1074 := by decide +kernel
      calc mant b * 2 ^ q.toNat < 2 ^ 53 * 2 ^ q.toNat :=
            Nat.mul_lt_mul_of_pos_right hm53 (by positivity)
        _ ≤ 2 ^ 53 * 2 ^ 971 := Nat.mul_le_mul_left _ h1
        _ ≤ 2 ^ 53 * 5 ^ 1074 := h2
    · have hz : (q + N).toNat = 0 := by omega
      rw [hz, pow_zero, mul_one]
      have h1 : 5 ^ N ≤ 5 ^ 1074 := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc mant b * 5 ^ N < 2 ^ 53 * 5 ^ N := Nat.mul_lt_mul_of_pos_right hm53 (by positivity)
        _ ≤ 2 ^ 53 * 5 ^ 1074 := Nat.mul_le_mul_left _ h1

/-- **A correctly rounded value of a positive finite double has at most 767 digits**, at
every decimal place K, once its trailing zeros are stripped. -/
theorem roundAt_digits_lt {b : ℕ} (hE : expField b < 2047) (K : ℤ) {d : ℕ}
    {k : ℤ} (hd : d % 10 ≠ 0)
    (h : (roundAt (magnitude b) K : ℚ) * 10 ^ K = d * 10 ^ k) : d < 10 ^ 767 := by
  set v := magnitude b with hv
  set R := roundAt v K with hRdef
  set q := expo b
  set N := (-q).toNat with hN
  obtain ⟨hM, hM53⟩ := magnitude_scaled hE
  set M0 := mant b * 2 ^ (q + N).toNat * 5 ^ N
  have hd0 : d ≠ 0 := fun h0 => hd (by simp [h0])
  have htK : (0 : ℚ) < 10 ^ K := zpow_pos (by norm_num) _
  have htk : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) _
  have hy0 : (0 : ℚ) < R * 10 ^ K := by
    rw [h]; have : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    positivity
  have hR0 : 0 < R := by
    have : (0 : ℚ) < R := pos_of_mul_pos_left hy0 htK.le
    exact_mod_cast this
  -- y · 10^N is a natural number n
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (R : ℚ) * 10 ^ K * 10 ^ N = n := by
    rcases le_or_gt 0 (K + N) with hKN | hKN
    · refine ⟨R.toNat * 10 ^ (K + N).toNat, ?_⟩
      have hc : ((R.toNat : ℕ) : ℚ) = (R : ℚ) := by
        have : ((R.toNat : ℕ) : ℤ) = R := Int.toNat_of_nonneg hR0.le
        exact_mod_cast this
      have e : (10 : ℚ) ^ K * 10 ^ N = 10 ^ (K + N).toNat := by
        rw [← zpow_natCast (10 : ℚ) N, ← zpow_add₀ (by norm_num), ← zpow_natCast,
          show (((K + N).toNat : ℕ) : ℤ) = K + N by omega]
      push_cast
      rw [hc, mul_assoc, e]
    · -- the rounding is exact: v / 10^K = M0 · 10^(−K − N) is an integer
      refine ⟨M0, ?_⟩
      have e : v / 10 ^ K = ((M0 * 10 ^ (-(K + N)).toNat : ℕ) : ℤ) := by
        rw [div_eq_iff htK.ne']
        push_cast
        rw [← hM, ← zpow_natCast (10 : ℚ) N, ← zpow_natCast (10 : ℚ) (-(K + N)).toNat,
          show (((-(K + N)).toNat : ℕ) : ℤ) = -(K + N) by omega, mul_assoc, mul_assoc,
          ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        rw [show (N : ℤ) + (-(K + N) + K) = 0 by ring, zpow_zero, mul_one]
      have hRe : R = ((M0 * 10 ^ (-(K + N)).toNat : ℕ) : ℤ) := by
        rw [hRdef]; unfold roundAt; rw [e, roundHalfEven_intCast]
      have hyv : (R : ℚ) * 10 ^ K = v := by
        rw [hRe, ← e, div_mul_cancel₀ v htK.ne']
      rw [hyv, hM]
  -- so k ≥ −N: otherwise d · 10^k = n · 10^(−N) forces k = −N
  have hk : -(N : ℤ) ≤ k := by
    by_contra hk
    have hk := not_le.mp hk
    have e : (d : ℚ) * 10 ^ k = n * 10 ^ (-(N : ℤ)) := by
      rw [← h, ← hn, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    have := (eq_of_mul_zpow_eq_of_le hd hk.le e).2
    omega
  -- d ≤ y · 10^N ≤ 2v · 10^N = 2 M0 < 2^54 · 5^1074 < 10^767
  have hdy : (d : ℚ) ≤ (R : ℚ) * 10 ^ K * 10 ^ N := by
    rw [h]
    have h1 : (1 : ℚ) ≤ 10 ^ ((N : ℤ) + k) := one_le_zpow₀ (by norm_num) (by omega)
    have e : (d : ℚ) * 10 ^ k * 10 ^ N = d * 10 ^ ((N : ℤ) + k) := by
      rw [← zpow_natCast (10 : ℚ) N, mul_assoc, ← zpow_add₀ (by norm_num), add_comm]
    rw [e]
    exact le_mul_of_one_le_right (by positivity) h1
  have h2v := (roundAt_mul_bounds K hR0).2
  have h10N : (0 : ℚ) ≤ 10 ^ N := by positivity
  have hyN : (R : ℚ) * 10 ^ K * 10 ^ N ≤ 2 * (v * 10 ^ N) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2v h10N
  rw [hM] at hyN
  have hlim : 2 * M0 < 10 ^ 767 :=
    ((Nat.mul_lt_mul_left (by norm_num)).mpr hM53).trans_le
      (by decide +kernel : 2 * (2 ^ 53 * 5 ^ 1074) ≤ (10 : ℕ) ^ 767)
  have hd2 : (d : ℚ) ≤ ((2 * M0 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; exact hdy.trans hyN
  exact lt_of_le_of_lt (by exact_mod_cast hd2) hlim

/-- An output that encodes v rounded at 10^K has at most 767 digits and decpt in
[−323, 309]. -/
theorem encodes_roundAt_bounds {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) {s : Bool}
    {K : ℤ} {out : DtoaOut} (h : Encodes s (roundAt (magnitude b) K * 10 ^ K) out) :
    out.digits.length ≤ 767 ∧ -323 ≤ out.decpt ∧ out.decpt ≤ 309 := by
  obtain ⟨d, k, hd, hy, rfl⟩ := h
  have hd0 : d ≠ 0 := fun h0 => hd (by simp [h0])
  dsimp only
  rw [digitString_length]
  refine ⟨(ndigits_le_iff _ _).mpr (roundAt_digits_lt hE K hd hy), ?_⟩
  have htK : (0 : ℚ) < 10 ^ K := zpow_pos (by norm_num) _
  have hR0 : 0 < roundAt (magnitude b) K := by
    have hy0 : (0 : ℚ) < roundAt (magnitude b) K * 10 ^ K := by
      rw [hy]; have : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
      positivity
    have : (0 : ℚ) < roundAt (magnitude b) K := pos_of_mul_pos_left hy0 htK.le
    exact_mod_cast this
  obtain ⟨y1, y2⟩ := roundAt_mul_bounds K hR0
  obtain ⟨v1, v2⟩ := magnitude_bounds hE hm
  rw [hy] at y1 y2
  have e1 := two_zpow_neg1075
  have e2 : (2 : ℚ) ^ (1025 : ℤ) = 2 * 2 ^ (1024 : ℤ) := by
    rw [show (1025 : ℤ) = 1 + 1024 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  exact decpt_range hd0 (by rw [e1]; linarith) (by rw [e2]; linarith)

/-! ## The specs -/

theorem specialOut_bounds {b : ℕ} {o : DtoaOut} (h : specialOut b = some o) :
    o.digits.length ≤ 8 ∧ (o.decpt = 9999 ∨ o.decpt = 1) := by
  unfold specialOut at h
  split_ifs at h <;> cases h
  · exact ⟨by dsimp only; decide, Or.inl rfl⟩
  · exact ⟨by dsimp only; decide, Or.inl rfl⟩
  · exact ⟨by dsimp only; decide, Or.inr rfl⟩

theorem finite_of_specialOut_none {b : ℕ} (hs : specialOut b = none) :
    expField b < 2047 ∧ 0 < mant b := by
  obtain ⟨-, hE, hm⟩ := of_specialOut_none hs
  rw [expField_mod] at hE
  rw [mant_mod] at hm
  exact ⟨hE, hm⟩

theorem abs_lt_of_range {x : ℤ} (h1 : -323 ≤ x) (h2 : x ≤ 309) : |x| < 2 ^ 31 := by
  rw [abs_lt]; constructor <;> omega

/-- **SPEC_01's outputs fit**: at most 17 digits, decpt in a C int. -/
theorem mode0Spec_bounds {b : ℕ} {out : DtoaOut} (h : Mode0Spec b out) :
    out.digits.length ≤ 17 ∧ |out.decpt| < 2 ^ 31 := by
  unfold Mode0Spec at h
  cases hs : specialOut b with
  | some o =>
    rw [hs] at h
    subst h
    obtain ⟨h1, h2⟩ := specialOut_bounds hs
    refine ⟨by omega, ?_⟩
    rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
  | none =>
    rw [hs] at h
    obtain ⟨hE, hm⟩ := finite_of_specialOut_none hs
    obtain ⟨d, k, hS, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := isShortest_bounds hE hm hS
    dsimp only
    rw [digitString_length]
    exact ⟨(ndigits_le_iff _ _).mpr h1, abs_lt_of_range h2 h3⟩

/-- **SPEC_02's outputs fit**: at most 767 digits, decpt in a C int. -/
theorem mode2Spec_bounds {b : ℕ} {nd : ℤ} {out : DtoaOut} (h : Mode2Spec b nd out) :
    out.digits.length ≤ 767 ∧ |out.decpt| < 2 ^ 31 := by
  unfold Mode2Spec at h
  cases hs : specialOut b with
  | some o =>
    rw [hs] at h
    subst h
    obtain ⟨h1, h2⟩ := specialOut_bounds hs
    refine ⟨by omega, ?_⟩
    rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
  | none =>
    rw [hs] at h
    obtain ⟨hE, hm⟩ := finite_of_specialOut_none hs
    obtain ⟨h1, h2, h3⟩ := encodes_roundAt_bounds hE hm h
    exact ⟨h1, abs_lt_of_range h2 h3⟩

/-- **SPEC_03 and SPEC_04's outputs fit**: at most 767 digits, decpt in a C int. The empty
result has decpt = −clampNdigits nd, at most INT_MAX − 1024 in size. -/
theorem mode3Spec_bounds {b : ℕ} {nd : ℤ} {out : DtoaOut} (h : Mode3Spec b nd out) :
    out.digits.length ≤ 767 ∧ |out.decpt| < 2 ^ 31 := by
  unfold Mode3Spec at h
  cases hs : specialOut b with
  | some o =>
    rw [hs] at h
    subst h
    obtain ⟨h1, h2⟩ := specialOut_bounds hs
    refine ⟨by omega, ?_⟩
    rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
  | none =>
    rw [hs] at h
    obtain ⟨hE, hm⟩ := finite_of_specialOut_none hs
    dsimp only at h
    split_ifs at h
    · subst h
      refine ⟨by dsimp only; decide, ?_⟩
      dsimp only
      unfold clampNdigits
      rw [abs_lt]
      constructor <;> omega
    · obtain ⟨h1, h2, h3⟩ := encodes_roundAt_bounds hE hm h
      exact ⟨h1, abs_lt_of_range h2 h3⟩

/-! ## The router twin -/

/-- **Mode 0 writes at most 17 digits**: USCALE_SHORT_BUFSIZE = 18 holds them and a NUL. -/
theorem dtoa_mode0_digits_length {b : ℕ} (hb : b < 2 ^ 64) (nd : ℤ) :
    (dtoa b 0 nd).digits.length ≤ 17 :=
  (mode0Spec_bounds (dtoa_mode0_correct b hb nd)).1

/-- **Mode 2 writes at most 767 digits**: USCALE_FIXED_BUFSIZE = 768 holds them and a NUL. -/
theorem dtoa_mode2_digits_length {b : ℕ} (hb : b < 2 ^ 64) {nd : ℤ} (h1 : -2 ^ 31 ≤ nd)
    (h2 : nd < 2 ^ 31) : (dtoa b 2 nd).digits.length ≤ 767 :=
  (mode2Spec_bounds (dtoa_mode2_correct b hb nd h1 h2)).1

/-- **Mode 3 writes at most 767 digits**. -/
theorem dtoa_mode3_digits_length {b : ℕ} (hb : b < 2 ^ 64) {nd : ℤ} (h1 : -2 ^ 31 ≤ nd)
    (h2 : nd < 2 ^ 31) : (dtoa b 3 nd).digits.length ≤ 767 :=
  (mode3Spec_bounds (dtoa_mode3_correct b hb nd h1 h2)).1

/-- **decpt fits a C int**, in modes 0, 2 and 3, for every pattern and every C `int`
ndigits. -/
theorem dtoa_decpt_lt {b : ℕ} (hb : b < 2 ^ 64) {mode : ℕ} (hmode : mode = 0 ∨ mode = 2 ∨ mode = 3)
    {nd : ℤ} (h1 : -2 ^ 31 ≤ nd) (h2 : nd < 2 ^ 31) : |(dtoa b mode nd).decpt| < 2 ^ 31 := by
  rcases hmode with rfl | rfl | rfl
  · exact (mode0Spec_bounds (dtoa_mode0_correct b hb nd)).2
  · exact (mode2Spec_bounds (dtoa_mode2_correct b hb nd h1 h2)).2
  · exact (mode3Spec_bounds (dtoa_mode3_correct b hb nd h1 h2)).2

end Uscale
