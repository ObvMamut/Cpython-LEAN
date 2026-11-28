/-
The router, `_Py_dg_dtoa`: modes 2 and 3 (docs/ARCHITECTURE.md#the-router, SPEC_02 to
SPEC_04).

`dtoa_mode2 fixed b nd` and `dtoa_mode3 fixed b nd` are routers for modes 2 and 3, given a
fixed width printer `fixed` for positive patterns (Cox's FixedWidth). `dtoa_mode2` with
`fixed_width` is the Lean twin of the C's mode 2. The C's mode 3 now follows
`dtoa_mode3_fast` (Mode3Fast.lean), which needs neither j nor FixedWidth; `dtoa_mode3` stays
as the first mode 3 router, proven with the exact FixedWidth below (`dtoa_mode3_correct_q`):
1. Infinity, NaN and zero are dtoa.c's own quick returns (`specialOut`).
2. Otherwise a = b % 2^63 is |x|, and j = ⌊log₁₀ |x|⌋ is `decimal_exponent a` (Exact.lean).
3. Mode 2: n = max(1, ndigits) significant digits. Mode 3: ndigits is clamped as dtoa.c does
   (`clampNdigits`), the place is k = −ndigits and n = j + 1 + ndigits = j + 1 − k.
   - n < 0: x < 10^(k−1) rounds to 0, so the digits are empty and decpt = k.
   - n = 0: x < 10^k rounds to 0 or to 10^k; one exact rounding decides: "" with decpt k,
     or "1" with decpt k + 1.
4. n ≤ 18 goes to the fixed printer, then Cox's trimZeros twice (`fixed_path`); n > 18 goes
   to the exact path (`exact_path`, Exact.lean), which clamps, rounds and strips.
5. The digits are those of d, and decpt = k + ndigits d.

What it proves:
- `dtoa_mode2_correct_of`, `dtoa_mode3_correct_of`: for any `fixed` that meets
  `FixedCorrect`, the router meets `DtoaMode2Correct` and `DtoaMode3Correct`.
- `dtoa_mode2_correct_q`, `dtoa_mode3_correct_q`: the same with the exact FixedWidth,
  `fixed_width_q` on `unpack64` (Fixed.lean), so with no hypothesis left. The C's FixedWidth
  is covered once it is shown equal to `fixed_width_q` on positive finite patterns and
  1 ≤ n ≤ 18 (`fixed_correct_of_eq`).
- `exact_calls_fit`: every exact rounding the router makes, at the clamped place, has
  numerator and denominator below 2^2560.

Why trimZeros twice: Cox's trimZeros removes at most 16 zeros (1, then 8, 4, 2, 1), and it
says so. At n = 18 the fixed printer can return c · 10^17 (for 1.0, 1e17, …), which has 17.
The second call removes the last one; on every other input it returns at its first check.

Relies on: Spec.lean; `magnitude_mod` and friends (Router.lean); `trim_zeros` and
`trim_zeros_spec`, `trim_step_spec` (UnroundedOps.lean); the roundHalfEven lemmas of
Rnd64.lean; Exact.lean; Fixed.lean.

Where it departs from Cox: Cox has no router. Mode 3's n ≤ 0 case and the exact path are new;
dtoa.c has both behaviours (docs/SPEC.md#spec_03-and-spec_04-mode-3).
-/
import Uscale.Fixed
import Uscale.Exact
import Uscale.Router

namespace Uscale

/-! ## Trimming the fixed printer's digits -/

/-- trimZeros keeps the value and positivity, and when x ends in a zero it raises p. -/
theorem trim_zeros_value (x : ℕ) (p : ℤ) (hx : 0 < x) :
    ((trim_zeros x p).1 : ℚ) * 10 ^ (trim_zeros x p).2 = (x : ℚ) * 10 ^ p ∧
      0 < (trim_zeros x p).1 ∧ (x % 10 = 0 → p + 1 ≤ (trim_zeros x p).2) := by
  unfold trim_zeros
  by_cases h : x % 10 ≠ 0
  · rw [ite_eq_left h]; exact ⟨rfl, hx, fun h' => absurd h' h⟩
  · rw [ite_eq_right h]
    have h10 : x = 10 * (x / 10) := by omega
    have h0p : 0 < x / 10 := by omega
    have h0v : ((x / 10 : ℕ) : ℚ) * 10 ^ (p + 1) = (x : ℚ) * 10 ^ p := by
      rw [zpow_add_one₀ (by norm_num)]
      conv_rhs => rw [h10]
      push_cast; ring
    obtain ⟨h1v, h1p, h1e⟩ := trim_step_spec 8 (x / 10, p + 1) h0p
    obtain ⟨h2v, h2p, h2e⟩ := trim_step_spec 4 _ h1p
    obtain ⟨h3v, h3p, h3e⟩ := trim_step_spec 2 _ h2p
    obtain ⟨h4v, h4p, h4e⟩ := trim_step_spec 1 _ h3p
    refine ⟨?_, h4p, fun _ => ?_⟩
    · rw [h4v, h3v, h2v, h1v]; exact h0v
    · simp only at h1e; omega

/-- Cox's trimZeros, twice: for 0 < x < 10^18, no trailing zero is left. -/
theorem trim_zeros_twice {x : ℕ} {p : ℤ} (hx : 0 < x) (hx18 : x < 10 ^ 18) :
    (trim_zeros (trim_zeros x p).1 (trim_zeros x p).2).1 % 10 ≠ 0 ∧
      ((trim_zeros (trim_zeros x p).1 (trim_zeros x p).2).1 : ℚ) *
        10 ^ (trim_zeros (trim_zeros x p).1 (trim_zeros x p).2).2 = (x : ℚ) * 10 ^ p := by
  obtain ⟨hv, hpos, hexp⟩ := trim_zeros_value x p hx
  set t := trim_zeros x p with ht
  -- t.1 has fewer than 17 trailing zeros
  have h17 : ¬ 10 ^ 17 ∣ t.1 := by
    by_cases h : x % 10 = 0
    · -- t.1 · 10^(t.2 − p) = x with t.2 − p ≥ 1, so t.1 ≤ x / 10 < 10^17
      have he := hexp h
      have hlt : t.1 < 10 ^ 17 := by
        have e1 : (t.1 : ℚ) * 10 ^ (t.2 - p) = x := by
          rw [zpow_sub₀ (by norm_num), ← mul_div_assoc, hv]; field_simp
        have e2 : (10 : ℚ) ≤ 10 ^ (t.2 - p) := by
          calc (10 : ℚ) = 10 ^ (1 : ℤ) := by norm_num
            _ ≤ 10 ^ (t.2 - p) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e3 : (x : ℚ) < 10 ^ 18 := by exact_mod_cast hx18
        have e4 : (0 : ℚ) ≤ t.1 := by positivity
        have : (t.1 : ℚ) < 10 ^ 17 := by nlinarith
        exact_mod_cast this
      intro hd
      have := Nat.le_of_dvd hpos hd
      omega
    · have : t = (x, p) := by rw [ht]; unfold trim_zeros; rw [ite_eq_left h]
      rw [this]
      intro hd
      exact h (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨10 ^ 16, by norm_num⟩ hd))
  obtain ⟨r1, r2, -, -⟩ := trim_zeros_spec t.1 t.2 hpos h17
  exact ⟨r1, by rw [r2, hv]⟩

/-- The fixed path: the fixed printer for n digits, then Cox's trimZeros twice. -/
def fixed_path (fixed : ℕ → ℕ → ℕ × ℤ) (a n : ℕ) : ℕ × ℤ :=
  trim_zeros (trim_zeros (fixed a n).1 (fixed a n).2).1 (trim_zeros (fixed a n).1 (fixed a n).2).2

theorem fixed_path_correct {fixed : ℕ → ℕ → ℕ × ℤ} (hF : FixedCorrect fixed) {a : ℕ}
    (ha : a < 2 ^ 63) (hE : expField a < 2047) (hm : 0 < mant a) {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ 18) :
    (fixed_path fixed a n).1 % 10 ≠ 0 ∧
      ((fixed_path fixed a n).1 : ℚ) * 10 ^ (fixed_path fixed a n).2 =
        roundAt (magnitude a) (sigPlace (magnitude a) n) * 10 ^ sigPlace (magnitude a) n := by
  obtain ⟨h1, h2, h3⟩ := hF a ha hE hm n hn1 hn2
  have hpos : 0 < (fixed a n).1 := lt_of_lt_of_le (Nat.one_le_pow _ _ (by norm_num)) h1
  have h18 : (fixed a n).1 < 10 ^ 18 :=
    lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hn2)
  obtain ⟨r1, r2⟩ := trim_zeros_twice (p := (fixed a n).2) hpos h18
  exact ⟨r1, by unfold fixed_path; rw [r2, h3]⟩

/-! ## The router -/

/-- The output for d · 10^k with no trailing zero: the digits of d, decpt = k + ndigits d. -/
def dtoa_digits (r : ℕ × ℤ) (s : Bool) : DtoaOut := ⟨digitString r.1, r.2 + ndigits r.1, s⟩

/-- The mode 2 router: max(1, ndigits) significant digits. -/
def dtoa_mode2 (fixed : ℕ → ℕ → ℕ × ℤ) (b : ℕ) (nd : ℤ) : DtoaOut :=
  match specialOut b with
  | some o => o
  | none =>
    let a := b % 2 ^ 63
    let n := max 1 nd
    dtoa_digits
      (if n ≤ 18 then fixed_path fixed a n.toNat else exact_path a (decimal_exponent a + 1 - n))
      (signBit b)

/-- The mode 3 router: rounded at 10^k, k = −ndigits after the clamp. -/
def dtoa_mode3 (fixed : ℕ → ℕ → ℕ × ℤ) (b : ℕ) (nd : ℤ) : DtoaOut :=
  match specialOut b with
  | some o => o
  | none =>
    let a := b % 2 ^ 63
    let k := -clampNdigits nd
    let n := decimal_exponent a + 1 - k
    if n < 0 then ⟨"", k, signBit b⟩
    else if n = 0 then
      if exact_round (mant a) (expo a) k = 0 then ⟨"", k, signBit b⟩ else ⟨"1", k + 1, signBit b⟩
    else
      dtoa_digits (if n ≤ 18 then fixed_path fixed a n.toNat else exact_path a k) (signBit b)

/-! ## Facts for the proofs -/

/-- What `specialOut b = none` says about b, and about a = b % 2^63. -/
theorem of_specialOut_none {b : ℕ} (hs : specialOut b = none) :
    b % 2 ^ 63 < 2 ^ 63 ∧ expField (b % 2 ^ 63) < 2047 ∧ 0 < mant (b % 2 ^ 63) := by
  have hexp : expField b ≠ 2047 := by
    intro h'; unfold specialOut at hs; simp [h'] at hs
  have hmant : mant b ≠ 0 := by
    intro h'; unfold specialOut at hs; simp [hexp, h'] at hs
  have hlt := expField_lt b
  refine ⟨Nat.mod_lt _ (by norm_num), ?_, ?_⟩
  · rw [expField_mod]; omega
  · rw [mant_mod]; omega

/-- Below 10^(j+1), with j = ⌊log₁₀ v⌋. -/
theorem lt_zpow_log_succ (v : ℚ) : v < (10 : ℚ) ^ (Int.log 10 v + 1) := by
  exact_mod_cast Int.lt_zpow_succ_log_self (b := 10) (by norm_num) v

theorem zpow_log_le {v : ℚ} (hv : 0 < v) : (10 : ℚ) ^ Int.log 10 v ≤ v := by
  exact_mod_cast Int.zpow_log_le_self (b := 10) (by norm_num) hv

/-- At or below the place of the leading digit, v rounds to at least 1. -/
theorem roundAt_pos {v : ℚ} (hv : 0 < v) {k : ℤ} (hk : k ≤ Int.log 10 v) :
    0 < roundAt v k := by
  unfold roundAt
  have h1 : (10 : ℚ) ^ k ≤ v :=
    (zpow_le_zpow_right₀ (by norm_num) hk).trans (zpow_log_le hv)
  have h2 : (1 : ℚ) ≤ v / 10 ^ k := by
    rw [le_div_iff₀ (zpow_pos (by norm_num) _)]; linarith
  have := le_roundHalfEven_of_lt (r := v / 10 ^ k) (n := 1) (by push_cast; linarith)
  omega

/-- Above the place of the leading digit, v rounds to 0 or 1. -/
theorem roundAt_le_one {v : ℚ} (hv : 0 < v) {k : ℤ} (hk : Int.log 10 v + 1 ≤ k) :
    0 ≤ roundAt v k ∧ roundAt v k ≤ 1 := by
  unfold roundAt
  have h10 : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) _
  have h1 : v < 10 ^ k :=
    (lt_zpow_log_succ v).trans_le (zpow_le_zpow_right₀ (by norm_num) hk)
  have h2 : v / 10 ^ k < 1 := by rw [div_lt_iff₀ h10]; linarith
  have h3 : 0 ≤ v / 10 ^ k := (div_pos hv h10).le
  constructor
  · exact le_roundHalfEven_of_lt (n := 0) (by push_cast; linarith)
  · exact roundHalfEven_le_of_lt (n := 1) (by push_cast; linarith)

/-- Two or more places above the leading digit, v rounds to 0. -/
theorem roundAt_eq_zero {v : ℚ} (hv : 0 < v) {k : ℤ} (hk : Int.log 10 v + 2 ≤ k) :
    roundAt v k = 0 := by
  unfold roundAt
  have h10 : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) _
  have h1 : v < 10 ^ (k - 1) :=
    (lt_zpow_log_succ v).trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have e : (10 : ℚ) ^ (k - 1) = 10 ^ k / 10 := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
  have h2 : v / 10 ^ k < 1 / 10 := by
    rw [div_lt_iff₀ h10]; rw [e] at h1; linarith
  have h3 : 0 ≤ v / 10 ^ k := (div_pos hv h10).le
  have a := le_roundHalfEven_of_lt (r := v / 10 ^ k) (n := 0) (by push_cast; linarith)
  have b := roundHalfEven_le_of_lt (r := v / 10 ^ k) (n := 0) (by push_cast; linarith)
  omega

/-- The output of a nonzero decimal with no trailing zero encodes it. -/
theorem encodes_digits {s : Bool} {y : ℚ} {r : ℕ × ℤ} (h1 : r.1 % 10 ≠ 0)
    (h2 : (r.1 : ℚ) * 10 ^ r.2 = y) : Encodes s y (dtoa_digits r s) :=
  ⟨r.1, r.2, h1, h2.symm, rfl⟩

/-! ## Mode 2 -/

/-- **The mode 2 router meets SPEC_02** for every pattern, given a correct fixed printer. -/
theorem dtoa_mode2_correct_of (fixed : ℕ → ℕ → ℕ × ℤ) (hF : FixedCorrect fixed) :
    DtoaMode2Correct (fun b _ nd => dtoa_mode2 fixed b nd) := by
  intro b _ nd _ _
  show Mode2Spec b nd (dtoa_mode2 fixed b nd)
  unfold Mode2Spec dtoa_mode2
  cases hs : specialOut b with
  | some o => rfl
  | none =>
    simp only
    obtain ⟨ha, hE, hm⟩ := of_specialOut_none hs
    rw [← magnitude_mod b]
    set a := b % 2 ^ 63
    set v := magnitude a
    have hv : 0 < v := magnitude_pos hm
    have hj : decimal_exponent a = Int.log 10 v := decimal_exponent_eq hE hm
    apply encodes_digits
    · split_ifs with hn
      · exact (fixed_path_correct hF ha hE hm (by omega) (by omega)).1
      · exact (exact_path_correct a _ (roundAt_pos hv (by rw [← hj]; omega))).1
    · split_ifs with hn
      · rw [(fixed_path_correct hF ha hE hm (by omega) (by omega)).2]
        rw [show ((max 1 nd).toNat : ℤ) = max 1 nd by omega]
      · rw [(exact_path_correct a _ (roundAt_pos hv (by rw [← hj]; omega))).2]
        rw [hj]; rfl

/-! ## Mode 3 -/

/-- **The mode 3 router meets SPEC_03 and SPEC_04** for every pattern, given a correct fixed
printer. -/
theorem dtoa_mode3_correct_of (fixed : ℕ → ℕ → ℕ × ℤ) (hF : FixedCorrect fixed) :
    DtoaMode3Correct (fun b _ nd => dtoa_mode3 fixed b nd) := by
  intro b _ nd _ _
  show Mode3Spec b nd (dtoa_mode3 fixed b nd)
  unfold Mode3Spec dtoa_mode3
  cases hs : specialOut b with
  | some o => rfl
  | none =>
    simp only
    obtain ⟨ha, hE, hm⟩ := of_specialOut_none hs
    rw [← magnitude_mod b]
    set a := b % 2 ^ 63
    set v := magnitude a
    set k := -clampNdigits nd
    have hv : 0 < v := magnitude_pos hm
    have hj : decimal_exponent a = Int.log 10 v := decimal_exponent_eq hE hm
    rw [hj]
    by_cases hn0 : Int.log 10 v + 1 - k < 0
    · -- rounds to 0, two or more places above the leading digit
      rw [ite_eq_left (roundAt_eq_zero hv (by omega)), ite_eq_left hn0]
    · rw [ite_eq_right hn0]
      by_cases hn1 : Int.log 10 v + 1 - k = 0
      · -- one place above: 0 or 1, decided by one exact rounding
        rw [ite_eq_left hn1]
        have hr := exact_round_eq (mant a) (expo a) k
        rw [show (mant a : ℚ) * 2 ^ expo a = v from rfl] at hr
        obtain ⟨r0, r1⟩ := roundAt_le_one hv (k := k) (by omega)
        by_cases hz : exact_round (mant a) (expo a) k = 0
        · rw [ite_eq_left hz]
          rw [hz, Nat.cast_zero] at hr
          rw [ite_eq_left hr.symm]
        · rw [ite_eq_right hz]
          have h1 : roundAt v k = 1 := by
            have : (exact_round (mant a) (expo a) k : ℤ) ≠ 0 := by exact_mod_cast hz
            omega
          rw [ite_eq_right (by omega), h1]
          have e1 : digitString 1 = "1" := by decide
          have e2 : ndigits 1 = 1 := by decide
          exact ⟨1, k, by decide, by push_cast; ring, by rw [e1, e2, Nat.cast_one]⟩
      · rw [ite_eq_right hn1]
        have hpos : 0 < roundAt v k := roundAt_pos hv (by omega)
        rw [ite_eq_right (by omega)]
        apply encodes_digits
        · split_ifs with hn
          · exact (fixed_path_correct hF ha hE hm (by omega) (by omega)).1
          · exact (exact_path_correct a _ hpos).1
        · split_ifs with hn
          · rw [(fixed_path_correct hF ha hE hm (by omega) (by omega)).2]
            have : sigPlace v ((Int.log 10 v + 1 - k).toNat : ℕ) = k := by
              unfold sigPlace; omega
            rw [this]
          · exact (exact_path_correct a _ hpos).2

/-! ## The exact path's integers fit in 2560 bits -/

/-- j ≤ 308 for every finite double, and j ≥ q when q < 0. -/
theorem decimal_exponent_bounds {a : ℕ} (hE : expField a < 2047) (hm : 0 < mant a) :
    decimal_exponent a ≤ 308 ∧ min 0 (expo a) ≤ decimal_exponent a + 1 := by
  rw [decimal_exponent_eq hE hm]
  have hv := magnitude_pos hm
  constructor
  · have h1 := magnitude_lt_two_pow_1024 hE
    have h2 : (2 : ℚ) ^ 1024 < (10 : ℚ) ^ 309 := by
      exact_mod_cast (by decide +kernel : (2 : ℕ) ^ 1024 < 10 ^ 309)
    have h3 : magnitude a < ((10 : ℕ) : ℚ) ^ ((309 : ℕ) : ℤ) := by
      rw [zpow_natCast]; push_cast; exact h1.trans h2
    have := (Int.lt_zpow_iff_log_lt (b := 10) (by norm_num) hv).mp h3
    omega
  · rcases le_or_gt 0 (expo a) with hq | hq
    · -- q ≥ 0: v ≥ 1, so j ≥ 0
      have h1 : (1 : ℚ) ≤ magnitude a := by
        unfold magnitude
        have : (1 : ℚ) ≤ mant a := by exact_mod_cast hm
        have : (1 : ℚ) ≤ 2 ^ expo a := one_le_zpow₀ (by norm_num) hq
        nlinarith
      have := (Int.zpow_le_iff_le_log (b := 10) (x := 0) (by norm_num) hv).mp
        (by simpa using h1)
      omega
    · -- q < 0: v ≥ 2^q ≥ 10^q, so j ≥ q
      have h1 : (10 : ℚ) ^ expo a ≤ magnitude a := by
        unfold magnitude
        have e : (10 : ℚ) ^ expo a = 2 ^ expo a * 5 ^ expo a := by
          rw [show (10 : ℚ) = 2 * 5 by norm_num, mul_zpow]
        have h5 : (5 : ℚ) ^ expo a ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hq.le
        have h2 : (0 : ℚ) < 2 ^ expo a := zpow_pos (by norm_num) _
        have : (1 : ℚ) ≤ mant a := by exact_mod_cast hm
        rw [e]; nlinarith
      have := (Int.zpow_le_iff_le_log (b := 10) (by norm_num) hv).mp (by exact_mod_cast h1)
      omega

/-- **Every exact rounding the router makes fits in 2560 bits**: the exact path, at
k ≤ j − 18 (n ≥ 19 in both modes) after the clamp, and mode 3's one-digit check at
k = j + 1, unclamped. -/
theorem exact_calls_fit {a : ℕ} (hE : expField a < 2047) (hm : 0 < mant a) :
    (∀ k, k ≤ decimal_exponent a - 18 →
      exact_num (mant a) (expo a) (exact_place (expo a) k) < 2 ^ 2560 ∧
        exact_den (expo a) (exact_place (expo a) k) < 2 ^ 2560) ∧
    exact_num (mant a) (expo a) (decimal_exponent a + 1) < 2 ^ 2560 ∧
      exact_den (expo a) (decimal_exponent a + 1) < 2 ^ 2560 := by
  obtain ⟨hj1, hj2⟩ := decimal_exponent_bounds hE hm
  have hq1 := neg1074_le_expo a
  have hq2 := expo_le hE
  have hm2 := mant_lt a
  refine ⟨fun k hk => ⟨exact_num_lt hm2 hq1 hq2, exact_den_lt hq1 (by omega)⟩,
    exact_num_lt_of_le hm2 hq1 hq2 hj2, exact_den_lt_of_le hq1 (by omega)⟩

/-! ## With the exact FixedWidth -/

theorem dtoa_mode2_correct_q :
    DtoaMode2Correct
      (fun b _ nd => dtoa_mode2 (fun a n => fixed_width_q (unpack64 a).1 (unpack64 a).2 n) b nd) :=
  dtoa_mode2_correct_of _ fixed_correct_q

theorem dtoa_mode3_correct_q :
    DtoaMode3Correct
      (fun b _ nd => dtoa_mode3 (fun a n => fixed_width_q (unpack64 a).1 (unpack64 a).2 n) b nd) :=
  dtoa_mode3_correct_of _ fixed_correct_q

end Uscale
