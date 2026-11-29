/-
The parser's twin is correct: `parse_digits` meets `ParseCorrect` (D-39).

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", `func Parse`
(fpfmt/fpfmt.go). `parse_digits` (Parse.lean) is the Lean twin of the C
`uscale_strtod_digits` (c/uscale.c, section 13).

What this file proves.
* `parse_digits_correct : ParseCorrect parse_digits`: for 0 < d < 2^64, whenever
  parse_digits d p returns a pattern b, b is a positive finite double (b < 2^63,
  expField b < 2047, mant b > 0) and rnd64 (d · 10^p) = some (magnitude b): b is the double
  nearest d · 10^p, ties to even.

How. Let y = d · 10^p, lp = log2_pow10 p, bits = Nat.size d and
e = min (53 − bits − lp) 1074, and z = y · 2^e.
* `parse_z_bounds`: since 2^(bits−1) ≤ d < 2^bits and 2^lp ≤ 10^p < 2^(lp+1), z < 2^54, and
  either z ≥ 2^52 (e = 53 − bits − lp) or e = 1074 (the subnormal cap).
* FastParse.lean's `uscale_correct_parse_of_range` gives u = ⟨z⟩: x = d · 2^(64 − bits) lies in
  [2^63, 2^64), and s = −(e − (64 − bits) + lp + 3) ≥ 8 because e ≤ 53 − bits − lp; s ≤ 63
  is the C's own check.
* `sh_iff`: u ≥ 2^55 − 2 exactly when z ≥ 2^53 − ½. For sh ∈ {0, 1}, (u >> sh) | (u & 1) is
  Cox's rsh(sh) (`or_and_one_eq_u_rsh`), so m = round(⟨z / 2^sh⟩) = roundHalfEven (z / 2^sh)
  by UnroundedOps.lean.
* `tail_correct`, in three cases, shows m · 2^−(e − sh) = rnd64Val y:
  - z < 2^53 − ½, sh = 0: quantumExp y = −e (`quantumExp_lo`), y / 2^−e = z;
  - z ≥ 2^53, sh = 1: quantumExp y = 1 − e (`quantumExp_hi`), y / 2^(1−e) = z / 2;
  - 2^53 − ½ ≤ z < 2^53, sh = 1: quantumExp y = −e and z rounds to 2^53 (a tie at
    2^53 − ½ goes to the even 2^53), while z / 2 rounds to 2^52, and
    2^53 · 2^−e = 2^52 · 2^(1−e).
* `encode_correct`: the encoding. m < 2^52 only when sh = 0 and e = 1074 (otherwise z ≥ 2^52
  and m ≥ 2^52), a subnormal with expField 0; otherwise expField = 1075 − e' ∈ [1, 2046] and
  mant = m. m · 2^−e' < 2^53 · 2^971 = 2^1024, so rnd64 takes its `some` branch.

Relies on: Parse.lean (`parse_digits`), FastParse.lean (`uscale_correct_parse_of_range`),
UnroundedOps.lean (`u_round_unrounded`, `u_rsh_unrounded`, `unrounded_nonneg`), Logs.lean
(`log2_pow10_eq`), Rnd64.lean (`rnd64_eq_some_iff_val`, `quantumExp_eq`,
`quantumExp_le_of_lt`, `le_quantumExp_of_le`, the roundHalfEven lemmas). No native_decide.
-/
import Uscale.Parse
import Uscale.FastParse
import Uscale.Rnd64

namespace Uscale

namespace ParseProof

/-! ### parse_digits in two pieces -/

/-- The end of `parse_digits`: the pattern of m · 2^−e', for a significand m, or `none`. -/
def encode (m : ℕ) (e' : ℤ) : Option ℕ :=
  if m = 0 ∨ 2 ^ 53 ≤ m then none
  else if m < 2 ^ 52 then some m
  else if 2047 ≤ 1075 - e' then none
  else some (m % 2 ^ 52 + (1075 - e').toNat * 2 ^ 52)

/-- The part of `parse_digits` after `uscale`, from u = ⟨z⟩ and the exponent e. -/
def tail (u : ℕ) (e : ℤ) : Option ℕ :=
  let sh : ℕ := if 2 ^ 55 - 2 ≤ u then 1 else 0
  encode (u_round ((u >>> sh) ||| (u &&& 1))) (e - sh)

theorem parse_digits_eq (d : ℕ) (p : ℤ) :
    parse_digits d p =
      if d = 0 ∨ p < -308 ∨ 341 < p then none else
      if 63 < (prescale (min (53 - (Nat.size d : ℤ) - log2_pow10 p) 1074 -
          (64 - (Nat.size d : ℤ))) p (log2_pow10 p)).s then none else
      tail (uscale (d <<< (64 - Nat.size d))
          (prescale (min (53 - (Nat.size d : ℤ) - log2_pow10 p) 1074 -
            (64 - (Nat.size d : ℤ))) p (log2_pow10 p)))
        (min (53 - (Nat.size d : ℤ) - log2_pow10 p) 1074) := rfl

/-! ### The encoding -/

/-- m · 2^−e' is below 2^1024 for m < 2^53 and e' ≥ −971. -/
theorem val_lt {m : ℕ} {e' : ℤ} (hm : m < 2 ^ 53) (he : -971 ≤ e') :
    (m : ℚ) * 2 ^ (-e') < 2 ^ 1024 := by
  have h1 : (m : ℚ) < 2 ^ 53 := by exact_mod_cast hm
  have h2 : (2 : ℚ) ^ (-e') ≤ 2 ^ (971 : ℕ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℚ) < 2 ^ (-e') := zpow_pos (by norm_num) _
  calc (m : ℚ) * 2 ^ (-e') < 2 ^ 53 * 2 ^ (-e') := mul_lt_mul_of_pos_right h1 h3
    _ ≤ 2 ^ 53 * 2 ^ (971 : ℕ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 ^ 1024 := by rw [← pow_add]

/-- **The encoding.** If rnd₆₄ of y is m · 2^−e' with e' ≤ 1074, and e' = 1074 whenever
m < 2^52, then the pattern `encode` returns is a positive finite double whose magnitude is
rnd₆₄ y. -/
theorem encode_correct {m : ℕ} {e' : ℤ} {r : ℕ} {y : ℚ} (hr : encode m e' = some r)
    (he : e' ≤ 1074) (hsub : m < 2 ^ 52 → e' = 1074)
    (hval : rnd64Val y = (m : ℚ) * 2 ^ (-e')) :
    r < 2 ^ 63 ∧ expField r < 2047 ∧ 0 < mant r ∧ rnd64 y = some (magnitude r) := by
  unfold encode at hr
  split_ifs at hr with h1 h2 h3
  · obtain rfl := Option.some.inj hr
    have he1 := hsub h2
    have hE : expField m = 0 := by unfold expField; rw [Nat.div_eq_of_lt h2, Nat.zero_mod]
    have hmant : mant m = m := by unfold mant fracField; rw [ite_eq_left hE, Nat.mod_eq_of_lt h2]
    have hexpo : expo m = -e' := by unfold expo; rw [ite_eq_left hE, he1]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [rnd64_eq_some_iff_val, magnitude, hmant, hexpo]
    exact ⟨hval, val_lt (by omega) (by omega)⟩
  · obtain rfl := Option.some.inj hr
    have hm1 : 2 ^ 52 ≤ m := by omega
    have hm2 : m < 2 ^ 53 := by omega
    have hF : ((1075 - e').toNat : ℤ) = 1075 - e' := Int.toNat_of_nonneg (by omega)
    set F := (1075 - e').toNat with hFdef
    have hF1 : 1 ≤ F := by omega
    have hF2 : F ≤ 2046 := by omega
    have hE : expField (m % 2 ^ 52 + F * 2 ^ 52) = F := by unfold expField; omega
    have hfrac : fracField (m % 2 ^ 52 + F * 2 ^ 52) = m - 2 ^ 52 := by
      unfold fracField; omega
    have hmant : mant (m % 2 ^ 52 + F * 2 ^ 52) = m := by
      unfold mant; rw [ite_eq_right (by omega), hfrac]; omega
    have hexpo : expo (m % 2 ^ 52 + F * 2 ^ 52) = -e' := by
      unfold expo; rw [ite_eq_right (by omega), hE]; omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [rnd64_eq_some_iff_val, magnitude, hmant, hexpo]
    exact ⟨hval, val_lt hm2 (by omega)⟩

/-! ### The extra shift -/

/-- ⟨z⟩ ≥ 2^55 − 2, the least unrounded value that rounds to 2^53, exactly when
z ≥ 2^53 − ½. -/
theorem sh_iff {z : ℚ} (hz : 0 ≤ z) :
    2 ^ 55 - 2 ≤ (unrounded z).toNat ↔ (2 : ℚ) ^ 53 - 1 / 2 ≤ z := by
  have h0 := unrounded_nonneg hz
  have key : (2 ^ 54 - 1 : ℤ) ≤ ⌊2 * z⌋ ↔ (((2 ^ 54 - 1 : ℤ)) : ℚ) ≤ 2 * z := Int.le_floor
  have hb : unrounded z = 2 * ⌊2 * z⌋ ∨ unrounded z = 2 * ⌊2 * z⌋ + 1 := by
    unfold unrounded; split_ifs <;> simp
  push_cast at key
  constructor
  · intro h
    have : (2 ^ 54 - 1 : ℤ) ≤ ⌊2 * z⌋ := by omega
    linarith [key.mp this]
  · intro h
    have := key.mpr (by linarith)
    omega

/-- For sh ∈ {0, 1}, the C's (u >> sh) | (u & 1) is Cox's rsh(sh): for sh = 1 the sticky
term of rsh is u & 1 again, for sh = 0 it is 0. -/
theorem or_and_one_eq_u_rsh (u sh : ℕ) (h : sh ≤ 1) :
    (u >>> sh) ||| (u &&& 1) = u_rsh u sh := by
  interval_cases sh
  · unfold u_rsh; simp
  · unfold u_rsh
    have : (1 <<< 1) - 1 = 1 := by decide
    rw [this]
    have h2 : (if u &&& 1 ≠ 0 then 1 else 0) = u &&& 1 := by
      rw [Nat.and_one_is_mod]; split_ifs <;> omega
    rw [h2, Nat.or_assoc, Nat.or_self]

/-! ### The spacing of doubles at y -/

/-- If z = y · 2^e lies in [2^52, 2^53), or below 2^53 at the cap e = 1074, the doubles near
y are spaced 2^−e. -/
theorem quantumExp_lo {y : ℚ} {e : ℤ} (hy : 0 < y) (he : e ≤ 1074) (h53 : y * 2 ^ e < 2 ^ 53)
    (h52 : 2 ^ 52 ≤ y * 2 ^ e ∨ e = 1074) : quantumExp y = -e := by
  have h2e : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) e
  apply le_antisymm
  · apply quantumExp_le_of_lt hy (by omega)
    rw [show -e + 53 = (53 : ℤ) - e by ring, zpow_sub₀ two_ne_zero, lt_div_iff₀ h2e]
    exact_mod_cast h53
  · rcases h52 with h | h
    · apply le_quantumExp_of_le
      rw [show -e + 52 = (52 : ℤ) - e by ring, zpow_sub₀ two_ne_zero, div_le_iff₀ h2e]
      exact_mod_cast h
    · rw [h]; exact neg1074_le_quantumExp y

/-- If z = y · 2^e lies in [2^53, 2^54), the doubles near y are spaced 2^(1−e). -/
theorem quantumExp_hi {y : ℚ} {e : ℤ} (he : e ≤ 1074) (h53 : 2 ^ 53 ≤ y * 2 ^ e)
    (h54 : y * 2 ^ e < 2 ^ 54) : quantumExp y = 1 - e := by
  have h2e : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) e
  apply quantumExp_eq (by omega)
  · rw [show 1 - e + 52 = (53 : ℤ) - e by ring, zpow_sub₀ two_ne_zero, div_le_iff₀ h2e]
    exact_mod_cast h53
  · rw [show 1 - e + 53 = (54 : ℤ) - e by ring, zpow_sub₀ two_ne_zero, lt_div_iff₀ h2e]
    exact_mod_cast h54

/-! ### After uscale -/

/-- **The part after uscale.** For y > 0 and z = y · 2^e with z < 2^54, e ≤ 1074, and
z ≥ 2^52 unless e = 1074, the pattern `tail ⟨z⟩ e` returns is the double nearest y. -/
theorem tail_correct {y z : ℚ} {e : ℤ} {r : ℕ} (hy : 0 < y) (hz : z = y * 2 ^ e)
    (hz54 : z < 2 ^ 54) (h52 : 2 ^ 52 ≤ z ∨ e = 1074) (he : e ≤ 1074)
    (hr : tail (unrounded z).toNat e = some r) :
    r < 2 ^ 63 ∧ expField r < 2047 ∧ 0 < mant r ∧ rnd64 y = some (magnitude r) := by
  have hz0 : 0 < z := by rw [hz]; positivity
  set u := (unrounded z).toNat with hu
  set sh : ℕ := if 2 ^ 55 - 2 ≤ u then 1 else 0 with hsh
  have hsh1 : sh ≤ 1 := by rw [hsh]; split_ifs <;> norm_num
  set m := u_round ((u >>> sh) ||| (u &&& 1)) with hmdef
  have hm : (m : ℚ) = (roundHalfEven (z / 2 ^ sh) : ℚ) := by
    have : (m : ℤ) = roundHalfEven (z / 2 ^ sh) := by
      rw [hmdef, or_and_one_eq_u_rsh u sh hsh1, hu, u_rsh_unrounded hz0.le]
      exact u_round_unrounded (by positivity)
    exact_mod_cast this
  have hr' : encode m (e - sh) = some r := hr
  have hq : rnd64Val y = (roundHalfEven (y / 2 ^ quantumExp y) : ℚ) * 2 ^ quantumExp y := rfl
  have hyz : ∀ k : ℤ, y / 2 ^ (k - e) = z / 2 ^ k := by
    intro k; rw [hz, zpow_sub₀ two_ne_zero]; field_simp
  by_cases hlo : z < 2 ^ 53 - 1 / 2
  · -- No extra shift: m = roundHalfEven z.
    have hsh0 : sh = 0 := by rw [hsh, ite_eq_right (by rw [hu, sh_iff hz0.le, not_le]; exact hlo)]
    rw [hsh0, pow_zero, div_one] at hm
    rw [hsh0] at hr'
    refine encode_correct hr' (by omega) (fun hm52 => ?_) ?_
    · rcases h52 with h | h
      · exfalso
        have h1 : (2 ^ 52 : ℤ) ≤ roundHalfEven z := by
          have := roundHalfEven_mono h
          rwa [show ((2 : ℚ) ^ 52) = ((2 ^ 52 : ℤ) : ℚ) by norm_num, roundHalfEven_intCast] at this
        have h2 : (2 ^ 52 : ℚ) ≤ m := by rw [hm]; exact_mod_cast h1
        have h3 : (m : ℚ) < 2 ^ 52 := by exact_mod_cast hm52
        linarith
      · simp [h]
    · rw [hq, quantumExp_lo hy he (by rw [← hz]; linarith) (by rw [← hz]; exact h52)]
      have : y / 2 ^ (-e) = z := by simpa using hyz 0
      rw [this, ← hm]
      simp
  · -- One more bit out: m = roundHalfEven (z / 2) ≥ 2^52.
    rw [not_lt] at hlo
    have hsh0 : sh = 1 := by rw [hsh, ite_eq_left (by rw [hu, sh_iff hz0.le]; exact hlo)]
    rw [hsh0, pow_one] at hm
    rw [hsh0] at hr'
    have hm52 : (2 ^ 52 : ℤ) ≤ roundHalfEven (z / 2) :=
      le_roundHalfEven_of_lt (by push_cast; linarith)
    refine encode_correct hr' (by omega) (fun h => ?_) ?_
    · exfalso
      have h2 : (2 ^ 52 : ℚ) ≤ m := by rw [hm]; exact_mod_cast hm52
      have h3 : (m : ℚ) < 2 ^ 52 := by exact_mod_cast h
      linarith
    · by_cases h53 : z < 2 ^ 53
      · -- z rounds up to 2^53, and z / 2 to 2^52.
        rw [hq, quantumExp_lo hy he (by rw [← hz]; exact h53) (Or.inl (by rw [← hz]; linarith))]
        have hyz0 : y / 2 ^ (-e) = z := by simpa using hyz 0
        have hn : roundHalfEven z = 2 ^ 53 := by
          rw [roundHalfEven_eq_iff, ite_eq_left (by norm_num)]
          push_cast
          constructor <;> linarith
        have hm' : roundHalfEven (z / 2) = 2 ^ 52 :=
          roundHalfEven_eq_of_abs_lt (by rw [abs_lt]; push_cast; constructor <;> linarith)
        rw [hyz0, hn, hm, hm']
        push_cast
        rw [show -(e - 1) = 1 + -e by ring, zpow_add₀ two_ne_zero]
        ring
      · rw [not_lt] at h53
        rw [hq, quantumExp_hi he (by rw [← hz]; exact h53) (by rw [← hz]; exact hz54)]
        have : y / 2 ^ (1 - e) = z / 2 := by simpa using hyz 1
        rw [this, ← hm]
        push_cast
        rw [show -(e - 1) = 1 - e by ring]

/-! ### The range of z -/

/-- z = d · 10^p · 2^e, for e = min (53 − bits d − lp) 1074, is below 2^54, and at least
2^52 unless e is the cap 1074. -/
theorem parse_z_bounds {d : ℕ} {p e : ℤ} (hd0 : 0 < d) (hp1 : -308 ≤ p) (hp2 : p ≤ 341)
    (he : e = min (53 - (Nat.size d : ℤ) - log2_pow10 p) 1074) :
    (d : ℚ) * 10 ^ p * 2 ^ e < 2 ^ 54 ∧ (2 ^ 52 ≤ (d : ℚ) * 10 ^ p * 2 ^ e ∨ e = 1074) := by
  set b := Nat.size d with hb
  set lp := log2_pow10 p with hlp
  have hb0 : 0 < b := Nat.size_pos.mpr hd0
  have hd1 : 2 ^ (b - 1) ≤ d := Nat.lt_size.mp (by omega)
  have hd2 : d < 2 ^ b := Nat.lt_size_self d
  have hlog : lp = Int.log 2 ((10 : ℚ) ^ p) := log2_pow10_eq (by omega) (by omega)
  have h10 : (0 : ℚ) < 10 ^ p := zpow_pos (by norm_num) p
  have h10lo : (2 : ℚ) ^ lp ≤ 10 ^ p := by
    rw [hlog]; exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) h10
  have h10hi : (10 : ℚ) ^ p < 2 ^ (lp + 1) := by
    rw [hlog]; exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) ((10 : ℚ) ^ p)
  have hdlo : (2 : ℚ) ^ ((b : ℤ) - 1) ≤ d := by
    rw [show (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) by omega, zpow_natCast]; exact_mod_cast hd1
  have hdhi : (d : ℚ) < 2 ^ (b : ℤ) := by rw [zpow_natCast]; exact_mod_cast hd2
  have h2e : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) e
  have hup : (d : ℚ) * 10 ^ p * 2 ^ e < 2 ^ ((b : ℤ) + (lp + 1) + e) := by
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
    exact mul_lt_mul_of_pos_right (mul_lt_mul'' hdhi h10hi (by positivity) h10.le) h2e
  have hlow : (2 : ℚ) ^ ((b : ℤ) - 1 + lp + e) ≤ (d : ℚ) * 10 ^ p * 2 ^ e := by
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hdlo h10lo (by positivity) (by positivity)) h2e.le
  constructor
  · calc _ < _ := hup
      _ ≤ (2 : ℚ) ^ (54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 54 := by norm_num
  · rcases le_or_gt (53 - (b : ℤ) - lp) 1074 with h | h
    · left
      calc (2 : ℚ) ^ 52 = 2 ^ ((b : ℤ) - 1 + lp + e) := by
            rw [show (b : ℤ) - 1 + lp + e = 52 by omega]; norm_num
        _ ≤ _ := hlow
    · right; omega

end ParseProof

/-! ### The main theorem -/

/-- **Parsing is correct.** For 0 < d < 2^64, whenever `parse_digits d p`, the twin of the
C's `uscale_strtod_digits`, returns a pattern b, b is a positive finite double and it is
rnd₆₄ (d · 10^p): the double nearest d · 10^p, ties to even. -/
theorem parse_digits_correct : ParseCorrect parse_digits := by
  intro d p r hd0 hd64 hr
  rw [ParseProof.parse_digits_eq] at hr
  split_ifs at hr with h1 h2
  obtain ⟨hp1, hp2⟩ : -308 ≤ p ∧ p ≤ 341 := by omega
  set b := Nat.size d with hb
  set lp := log2_pow10 p with hlp
  set e : ℤ := min (53 - (b : ℤ) - lp) 1074 with he
  have hb64 : b ≤ 64 := Nat.size_le.mpr hd64
  have hb0 : 0 < b := Nat.size_pos.mpr hd0
  have hx1 : 2 ^ 63 ≤ d <<< (64 - b) := by
    rw [Nat.shiftLeft_eq]
    calc 2 ^ 63 = 2 ^ (b - 1) * 2 ^ (64 - b) := by rw [← pow_add]; congr 1; omega
      _ ≤ d * 2 ^ (64 - b) := Nat.mul_le_mul_right _ (Nat.lt_size.mp (by omega))
  have hx2 : d <<< (64 - b) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc d * 2 ^ (64 - b) < 2 ^ b * 2 ^ (64 - b) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self d) (by positivity)
      _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have hs : (prescale (e - (64 - (b : ℤ))) p lp).s = -(e - (64 - (b : ℤ)) + lp + 3) := rfl
  rw [hs] at h2
  have hU : (uscale (d <<< (64 - b)) (prescale (e - (64 - (b : ℤ))) p lp) : ℤ) =
      uscaleQ (d <<< (64 - b)) (e - (64 - (b : ℤ))) p :=
    uscale_correct_parse_of_range (d <<< (64 - b)) (e - (64 - (b : ℤ))) p hx1 hx2
      hp1 hp2 (by omega) (by omega)
  have hxz : ((d <<< (64 - b) : ℕ) : ℚ) * 2 ^ (e - (64 - (b : ℤ))) * 10 ^ p =
      (d : ℚ) * 10 ^ p * 2 ^ e := by
    have h2 : (2 : ℚ) ^ (64 - b) * 2 ^ (e - (64 - (b : ℤ))) = 2 ^ e := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      push_cast [hb64]
      ring
    rw [Nat.shiftLeft_eq]
    push_cast
    calc (d : ℚ) * 2 ^ (64 - b) * 2 ^ (e - (64 - (b : ℤ))) * 10 ^ p =
          (d : ℚ) * 10 ^ p * ((2 : ℚ) ^ (64 - b) * 2 ^ (e - (64 - (b : ℤ)))) := by ring
      _ = _ := by rw [h2]
  have hu : uscale (d <<< (64 - b)) (prescale (e - (64 - (b : ℤ))) p lp) =
      (unrounded ((d : ℚ) * 10 ^ p * 2 ^ e)).toNat := by
    rw [uscaleQ, hxz] at hU
    omega
  rw [hu] at hr
  obtain ⟨hz54, h52⟩ := ParseProof.parse_z_bounds hd0 hp1 hp2 he
  exact ParseProof.tail_correct (mul_pos (by exact_mod_cast hd0) (zpow_pos (by norm_num) p))
    rfl hz54 h52 (min_le_right _ _) hr

/-- Truncated parsing (D-43). Both ends of [d · 10^p, (d + 1) · 10^p] parse to the same double,
by `parse_digits_correct`, and the values that round to a given double form an interval
(`rnd64_convex`), so every value between the ends rounds to it too. -/
theorem parse_trunc_correct : ParseTruncCorrect parse_trunc := by
  intro d p b y hd hd64 hb hlo hhi
  unfold parse_trunc at hb
  split_ifs at hb with hfit
  cases h1 : parse_digits d p with
  | none => simp [h1] at hb
  | some a =>
    cases h2 : parse_digits (d + 1) p with
    | none => simp [h1, h2] at hb
    | some a' =>
      simp only [h1, h2] at hb
      split_ifs at hb with haa
      obtain rfl : a = b := Option.some.inj hb
      subst haa
      obtain ⟨hb63, hexp, hmant, hr1⟩ := parse_digits_correct d p a hd hd64 h1
      obtain ⟨-, -, -, hr2⟩ := parse_digits_correct (d + 1) p a (Nat.succ_pos d) (by omega) h2
      push_cast at hr2
      have h0 : (0 : ℚ) ≤ (d : ℚ) * 10 ^ p := by positivity
      exact ⟨hb63, hexp, hmant, rnd64_convex h0 hlo hhi hr1 hr2⟩

end Uscale
