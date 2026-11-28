/-
The decision at the end of Cox's Short, on an abstract window: the novel part of the proof
of `short_q_correct` (Short.lean).

Everything here is scaled by 10^p. The round trip interval of the double v, times 10^p, is
the window W = [L, U], or (L, U) when the significand is odd; X = v · 10^p. Short computes
dmin and dmax, the least and greatest integers in W, and returns:
1. if a multiple of 10 lies in [dmin, dmax], that multiple with its zeros trimmed;
2. else if dmin = dmax, that integer;
3. else round(X), to nearest, ties to even.

What this file proves:
* `isShortest_of_shortestAt`: `IsShortest` (Spec.lean) follows from its scaled form
  `ShortestAt`, once rnd₆₄ y = v is known to mean that y · 10^p lies in W;
* `win_ten_mul_unique`: a window narrower than 10 holds at most one multiple of 10;
* `digits_of_no_ten` (cases 2 and 3): with no multiple of 10 in W, no decimal in W has fewer
  digits than an integer in W, and one with as many digits is an integer;
* `digits_of_ten` (case 1): the multiple of 10 in W, with its zeros trimmed, has the fewest
  digits; any other decimal in W with as many digits is strictly farther from X;
* `short_pick_correct`: the three cases together, as `ShortestAt`.

Hypotheses on the window, which Short.lean proves for every positive finite double:
U − L < 10; 1 ≤ L; U < 10^18 (so that trimZeros sees at most 16 zeros); dmin ≤ dmax; round(X)
lies in W when W holds two integers; and `hsmall`: if 9 ≥ L and 10 ≤ U then X > 19/2.

`hsmall` is not in Cox's prose. It matters only when W reaches down to one-digit integers,
which happens only for the two smallest subnormals: there 10 and a one-digit integer can both
be valid with the same digit count, 1, and case 1 must still return the closer one, 10.

Relies on: UnroundedOps.lean (trim_zeros_spec); Spec.lean's `IsShortest`, `ndigits`,
`roundHalfEven`; Mathlib's `Nat.digits_length_le_iff` and `Nat.lt_digits_length_iff`.
-/
import Uscale.UnroundedOps

namespace Uscale

/-! ## The window and the scaled statement -/

/-- The scaled round trip set: [L, U] when `closed`, (L, U) otherwise. -/
def Win (L U : ℚ) (closed : Bool) (y : ℚ) : Prop :=
  if closed then L ≤ y ∧ y ≤ U else L < y ∧ y < U

/-- `IsShortest` with every value multiplied by 10^p: W is the scaled round trip set, X the
scaled value, and the candidate d · 10^κ stands for d · 10^(κ − p). -/
structure ShortestAt (W : ℚ → Prop) (X : ℚ) (d : ℕ) (κ : ℤ) : Prop where
  no_trailing_zero : d % 10 ≠ 0
  valid : W (d * 10 ^ κ)
  shortest : ∀ (d' : ℕ) (κ' : ℤ), W (d' * 10 ^ κ') → ndigits d ≤ ndigits d'
  closest : ∀ (d' : ℕ) (κ' : ℤ), W (d' * 10 ^ κ') → ndigits d' = ndigits d →
    |(d : ℚ) * 10 ^ κ - X| ≤ |(d' : ℚ) * 10 ^ κ' - X|
  tie_even : ∀ (d' : ℕ) (κ' : ℤ), W (d' * 10 ^ κ') → ndigits d' = ndigits d →
    |(d' : ℚ) * 10 ^ κ' - X| = |(d : ℚ) * 10 ^ κ - X| → (d' : ℚ) * 10 ^ κ' ≠ d * 10 ^ κ →
    d % 2 = 0

theorem scale_mul_zpow (a : ℚ) (k p : ℤ) : a * 10 ^ k * 10 ^ p = a * 10 ^ (k + p) := by
  rw [zpow_add₀ (by norm_num), mul_assoc]

/-- **From the scaled statement to `IsShortest`.** -/
theorem isShortest_of_shortestAt {v X : ℚ} {W : ℚ → Prop} {p : ℤ} {d : ℕ} {k : ℤ}
    (hW : ∀ y : ℚ, 0 ≤ y → (rnd64 y = some v ↔ W (y * 10 ^ p)))
    (hX : X = v * 10 ^ p) (h : ShortestAt W X d (k + p)) : IsShortest v d k := by
  have hp : (0 : ℚ) < 10 ^ p := zpow_pos (by norm_num) p
  have hrt : ∀ (d' : ℕ) (k' : ℤ), rnd64 (d' * 10 ^ k') = some v → W (d' * 10 ^ (k' + p)) := by
    intro d' k' h'
    have := (hW _ (by positivity)).mp h'
    rwa [scale_mul_zpow] at this
  have hdist : ∀ (a : ℕ) (j : ℤ), |(a : ℚ) * 10 ^ (j + p) - X| = |(a : ℚ) * 10 ^ j - v| * 10 ^ p := by
    intro a j
    rw [hX, ← scale_mul_zpow, ← sub_mul, abs_mul, abs_of_pos hp]
  refine ⟨h.no_trailing_zero, ?_, ?_, ?_, ?_⟩
  · rw [hW _ (by positivity), scale_mul_zpow]; exact h.valid
  · intro d' k' h'; exact h.shortest d' (k' + p) (hrt d' k' h')
  · intro d' k' h' hn
    have := h.closest d' (k' + p) (hrt d' k' h') hn
    rw [hdist, hdist] at this
    exact le_of_mul_le_mul_right this hp
  · intro d' k' h' hn heq hne
    refine h.tie_even d' (k' + p) (hrt d' k' h') hn (by rw [hdist, hdist, heq]) ?_
    intro h2; apply hne
    rw [← scale_mul_zpow, ← scale_mul_zpow] at h2
    exact mul_right_cancel₀ hp.ne' h2

/-! ## The window -/

section Window

variable {L U X : ℚ} {c : Bool}

theorem win_bounds {y : ℚ} (h : Win L U c y) : L ≤ y ∧ y ≤ U := by
  unfold Win at h
  split_ifs at h
  · exact h
  · exact ⟨h.1.le, h.2.le⟩

theorem win_convex {a y b : ℚ} (ha : Win L U c a) (hb : Win L U c b) (h1 : a ≤ y)
    (h2 : y ≤ b) : Win L U c y := by
  unfold Win at *
  split_ifs at * <;> exact ⟨by linarith [ha.1], by linarith [hb.2]⟩

theorem win_ge_one (hL : 1 ≤ L) {y : ℚ} (h : Win L U c y) : 1 ≤ y :=
  hL.trans (win_bounds h).1

/-- A window narrower than 10 holds at most one multiple of 10. -/
theorem win_ten_mul_unique (hw : U - L < 10) {a b : ℤ} (ha : Win L U c (10 * a))
    (hb : Win L U c (10 * b)) : a = b := by
  obtain ⟨ha1, ha2⟩ := win_bounds ha
  obtain ⟨hb1, hb2⟩ := win_bounds hb
  have h1 : (a : ℚ) < b + 1 := by linarith
  have h2 : (b : ℚ) < a + 1 := by linarith
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

end Window

/-! ## Digit counts -/

theorem ndigits_le_iff (d k : ℕ) : ndigits d ≤ k ↔ d < 10 ^ k :=
  Nat.digits_length_le_iff (by norm_num) d

theorem lt_ndigits_iff (d k : ℕ) : k < ndigits d ↔ 10 ^ k ≤ d :=
  Nat.lt_digits_length_iff (by norm_num) d

theorem lt_ten_pow_ndigits (d : ℕ) : d < 10 ^ ndigits d := (ndigits_le_iff d _).mp le_rfl

theorem ndigits_pos {d : ℕ} (hd : 0 < d) : 0 < ndigits d :=
  (lt_ndigits_iff d 0).mpr (by rw [pow_zero]; exact hd)

theorem ten_pow_ndigits_sub_one_le {d : ℕ} (hd : 0 < d) : 10 ^ (ndigits d - 1) ≤ d :=
  (lt_ndigits_iff d _).mp (by have := ndigits_pos hd; omega)

theorem ndigits_mono {a b : ℕ} (h : a ≤ b) : ndigits a ≤ ndigits b :=
  (ndigits_le_iff a _).mpr (lt_of_le_of_lt h (lt_ten_pow_ndigits b))

/-- d · 10^κ with κ ≥ 1 is 10 times an integer. -/
theorem ten_mul_of_one_le (d : ℕ) {κ : ℤ} (h : 1 ≤ κ) :
    (d : ℚ) * 10 ^ κ = 10 * (((d * 10 ^ (κ - 1).toNat : ℕ) : ℤ) : ℚ) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, κ = (j : ℤ) + 1 := ⟨(κ - 1).toNat, by omega⟩
  have : ((j : ℤ) + 1 - 1).toNat = j := by omega
  rw [this, zpow_add_one₀ (by norm_num), zpow_natCast]; push_cast; ring

/-- Two scalings of naturals that agree: the one with the lower exponent is the other times a
power of 10. -/
theorem nat_eq_of_scale {a b : ℕ} {i j : ℤ} (h : (a : ℚ) * 10 ^ i = b * 10 ^ j) (hij : i ≤ j) :
    a = b * 10 ^ (j - i).toNat := by
  have hj : j = i + ((j - i).toNat : ℤ) := by omega
  rw [hj, zpow_add₀ (by norm_num), zpow_natCast] at h
  have h10 : (10 : ℚ) ^ i ≠ 0 := zpow_ne_zero _ (by norm_num)
  have : (a : ℚ) = b * 10 ^ (j - i).toNat := by
    apply mul_right_cancel₀ h10; rw [h]; ring
  exact_mod_cast this

/-- A decimal d · 10^κ with κ ≤ 0 is at most d. -/
theorem scaled_le_self (d : ℕ) {κ : ℤ} (h : κ ≤ 0) : (d : ℚ) * 10 ^ κ ≤ d := by
  have := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℚ) ≤ 10) h
  have hd : (0 : ℚ) ≤ d := by positivity
  nlinarith

/-! ## Cases 2 and 3: no multiple of 10 in the window -/

section Cases

variable {L U X : ℚ} {c : Bool}

/-- With no multiple of 10 in W and an integer D in W: no decimal in W has fewer digits than
D, and one with as many digits has exponent 0, so it is an integer. -/
theorem digits_of_no_ten (hL : 1 ≤ L) (hno : ∀ a : ℤ, ¬ Win L U c (10 * a)) {D : ℕ}
    (hD : Win L U c D) {d' : ℕ} {κ : ℤ} (hY : Win L U c (d' * 10 ^ κ)) :
    ndigits D ≤ ndigits d' ∧ (ndigits d' = ndigits D → κ = 0) := by
  have hD0 : 0 < D := by
    have := win_ge_one hL hD
    exact_mod_cast (show (0 : ℚ) < D by linarith)
  have hd0 : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with h | h
    · have := win_ge_one hL hY; rw [h] at this; norm_num at this
    · exact h
  have hκ : κ ≤ 0 := by
    by_contra h
    rw [ten_mul_of_one_le d' (by omega)] at hY
    exact hno _ hY
  set n := ndigits D with hn
  set n' := ndigits d' with hn'
  have hn1 : 1 ≤ n := ndigits_pos hD0
  have key : ¬ (n' < n ∨ (n' = n ∧ κ < 0)) := by
    intro hc
    have hd'lt : (d' : ℚ) < 10 ^ n' := by exact_mod_cast lt_ten_pow_ndigits d'
    have hYlt : (d' : ℚ) * 10 ^ κ < 10 ^ (n - 1) := by
      rcases hc with hc | ⟨hc, hκ'⟩
      · calc (d' : ℚ) * 10 ^ κ ≤ d' := scaled_le_self d' hκ
          _ < 10 ^ n' := hd'lt
          _ ≤ 10 ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      · have h1 : (10 : ℚ) ^ κ ≤ 10 ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : (10 : ℚ) ^ n = 10 * 10 ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [← hc] at h2
        have hd : (0 : ℚ) ≤ d' := by positivity
        calc (d' : ℚ) * 10 ^ κ ≤ d' * 10 ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left h1 hd
          _ < 10 ^ n' * 10 ^ (-1 : ℤ) := by
            apply mul_lt_mul_of_pos_right hd'lt; positivity
          _ = 10 ^ (n - 1) := by rw [h2, hc]; ring
    have hDge : (10 : ℚ) ^ (n - 1) ≤ D := by exact_mod_cast ten_pow_ndigits_sub_one_le hD0
    have hW : Win L U c ((10 : ℚ) ^ (n - 1)) := win_convex hY hD hYlt.le hDge
    rcases Nat.lt_or_ge 1 n with h2 | h2
    · apply hno ((10 ^ (n - 2) : ℕ) : ℤ)
      have : (10 : ℚ) ^ (n - 1) = 10 * (((10 ^ (n - 2) : ℕ) : ℤ) : ℚ) := by
        push_cast; rw [← pow_succ']; congr 1; omega
      rwa [← this]
    · have hn1' : n - 1 = 0 := by omega
      rw [hn1', pow_zero] at hYlt
      have := win_ge_one hL hY
      linarith
  refine ⟨by omega, fun h => by omega⟩

end Cases

/-! ## Case 1: the multiple of 10 in the window -/

section Case1

variable {L U X : ℚ} {c : Bool}

/-- With Y₀ = Dt · 10^κt in W, κt ≥ 1 and Dt without trailing zero: no decimal in W has
fewer digits than Dt, and one with as many digits is Y₀ itself or strictly farther from X. -/
theorem digits_of_ten (hL : 1 ≤ L) (hw : U - L < 10) (hsmall : L ≤ 9 → 10 ≤ U → 19 / 2 < X)
    {Dt : ℕ} {κt : ℤ} (hκt : 1 ≤ κt) (hDt : Dt % 10 ≠ 0) (hY0 : Win L U c (Dt * 10 ^ κt))
    {d' : ℕ} {κ : ℤ} (hY : Win L U c (d' * 10 ^ κ)) :
    ndigits Dt ≤ ndigits d' ∧ (ndigits d' = ndigits Dt →
      (d' : ℚ) * 10 ^ κ = Dt * 10 ^ κt ∨
        |(Dt : ℚ) * 10 ^ κt - X| < |(d' : ℚ) * 10 ^ κ - X|) := by
  have hDt0 : 0 < Dt := by
    rcases Nat.eq_zero_or_pos Dt with h | h
    · have := win_ge_one hL hY0; rw [h] at this; norm_num at this
    · exact h
  have hd0 : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with h | h
    · have := win_ge_one hL hY; rw [h] at this; norm_num at this
    · exact h
  have hY0' := hY0
  rw [ten_mul_of_one_le Dt hκt] at hY0'
  rcases le_or_gt 1 κ with hκ | hκ
  · -- κ ≥ 1: the candidate is a multiple of 10 too, so it is Y₀
    have hY' := hY
    rw [ten_mul_of_one_le d' hκ] at hY'
    have heq := win_ten_mul_unique hw hY' hY0'
    have hval : (d' : ℚ) * 10 ^ κ = Dt * 10 ^ κt := by
      rw [ten_mul_of_one_le d' hκ, ten_mul_of_one_le Dt hκt, heq]
    refine ⟨?_, fun _ => Or.inl hval⟩
    rcases le_or_gt κ κt with h | h
    · exact ndigits_mono (by
        rw [nat_eq_of_scale hval h]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exfalso
      have := nat_eq_of_scale hval.symm h.le
      apply hDt
      rw [this, show (κ - κt).toNat = ((κ - κt).toNat - 1) + 1 by omega, pow_succ]
      simp [Nat.mul_mod]
  · -- κ ≤ 0
    set nt := ndigits Dt with hnt
    set n' := ndigits d' with hn'
    have hnt1 : 1 ≤ nt := ndigits_pos hDt0
    by_cases hlt : nt < n'
    · exact ⟨hlt.le, fun h => by omega⟩
    have hle : n' ≤ nt := by omega
    have hd'lt : (d' : ℚ) < 10 ^ n' := by exact_mod_cast lt_ten_pow_ndigits d'
    have hYlt : (d' : ℚ) * 10 ^ κ < 10 ^ nt :=
      calc (d' : ℚ) * 10 ^ κ ≤ d' := scaled_le_self d' (by omega)
        _ < 10 ^ n' := hd'lt
        _ ≤ 10 ^ nt := pow_le_pow_right₀ (by norm_num) hle
    have hDge : (10 : ℚ) ^ (nt - 1) ≤ Dt := by exact_mod_cast ten_pow_ndigits_sub_one_le hDt0
    have h10k : (10 : ℚ) ≤ 10 ^ κt := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 10) hκt
    have hntpow : (10 : ℚ) ^ nt = 10 ^ (nt - 1) * 10 := by
      rw [← pow_succ]; congr 1; omega
    have hY0ge : (10 : ℚ) ^ nt ≤ Dt * 10 ^ κt := by
      rw [hntpow]
      exact mul_le_mul hDge h10k (by norm_num) (by positivity)
    have hW : Win L U c ((10 : ℚ) ^ nt) := win_convex hY hY0 hYlt.le hY0ge
    have h10 : (10 : ℚ) ^ nt = 10 * (((10 ^ (nt - 1) : ℕ) : ℤ) : ℚ) := by
      push_cast; rw [hntpow]; ring
    rw [h10] at hW
    have heq := win_ten_mul_unique hw hW hY0'
    -- so Y₀ = 10^nt, and then Dt = 1, κt = 1
    have hY0val : (Dt : ℚ) * 10 ^ κt = 10 ^ nt := by
      rw [ten_mul_of_one_le Dt hκt, h10, heq]
    have hκt1 : κt = 1 := by
      by_contra hne
      have h100 : (100 : ℚ) ≤ 10 ^ κt := by
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 10) (show (2 : ℤ) ≤ κt by omega)
        norm_num at this; linarith
      have : (10 : ℚ) ^ nt * 10 ≤ Dt * 10 ^ κt := by
        calc (10 : ℚ) ^ nt * 10 = 10 ^ (nt - 1) * 100 := by rw [hntpow]; ring
          _ ≤ Dt * 10 ^ κt := mul_le_mul hDge h100 (by norm_num) (by positivity)
      rw [hY0val] at this
      have : (0 : ℚ) < 10 ^ nt := by positivity
      linarith
    rw [hκt1, zpow_one] at hY0val
    have hDtval : Dt = 10 ^ (nt - 1) := by
      have : (Dt : ℚ) = 10 ^ (nt - 1) := by
        have := hY0val; rw [hntpow] at this
        exact mul_right_cancel₀ (by norm_num) this
      exact_mod_cast this
    have hnt_one : nt = 1 := by
      by_contra hne
      apply hDt
      rw [hDtval, show nt - 1 = (nt - 2) + 1 by omega, pow_succ]
      simp
    have hn'1 : n' = 1 := by
      have := ndigits_pos hd0; omega
    refine ⟨by omega, fun _ => Or.inr ?_⟩
    -- the candidate is a one-digit decimal ≤ 9, Y₀ = 10, and X > 19/2
    have hY0v : (Dt : ℚ) * 10 ^ κt = 10 := by
      rw [hκt1, zpow_one, hDtval, hnt_one]; norm_num
    have hd'9 : (d' : ℚ) ≤ 9 := by
      have : d' < 10 := by
        have := lt_ten_pow_ndigits d'; rw [← hn', hn'1] at this; simpa using this
      have : d' ≤ 9 := by omega
      exact_mod_cast this
    have hY9 : (d' : ℚ) * 10 ^ κ ≤ 9 := (scaled_le_self d' (by omega)).trans hd'9
    have hL9 : L ≤ 9 := (win_bounds hY).1.trans hY9
    have hU10 : 10 ≤ U := by have := (win_bounds hY0).2; rw [hY0v] at this; exact this
    have hX := hsmall hL9 hU10
    rw [hY0v, abs_sub_comm (d' * 10 ^ κ : ℚ) X, abs_of_pos (by linarith : (0 : ℚ) < X - d' * 10 ^ κ)]
    rw [abs_lt]; constructor <;> linarith

end Case1

/-! ## Rounding to nearest, ties to even -/

/-- roundHalfEven r is within ½ of r and at least as close as any other integer. -/
theorem rhe_closest (r : ℚ) (k : ℤ) : |(roundHalfEven r : ℚ) - r| ≤ |(k : ℚ) - r| := by
  have h1 := Int.floor_le r
  have h2 := Int.lt_floor_add_one r
  have hk : (k : ℚ) ≤ ⌊r⌋ ∨ (⌊r⌋ : ℚ) + 1 ≤ k := by
    rcases le_or_gt k ⌊r⌋ with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hdk : r - ⌊r⌋ ≤ |(k : ℚ) - r| ∧ (⌊r⌋ : ℚ) + 1 - r ≤ |(k : ℚ) - r| ∨
      r - ⌊r⌋ ≤ |(k : ℚ) - r| ∨ (⌊r⌋ : ℚ) + 1 - r ≤ |(k : ℚ) - r| := by
    right
    rcases hk with hk | hk
    · left; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · right; rw [abs_of_nonneg (by linarith)]; linarith
  unfold roundHalfEven
  split_ifs with ha hb hc
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases hdk with ⟨h, _⟩ | h | h <;> linarith
  · push_cast; rw [abs_of_nonneg (by linarith)]
    rcases hdk with ⟨_, h⟩ | h | h <;> linarith
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases hdk with ⟨h, _⟩ | h | h <;> linarith
  · push_cast; rw [abs_of_nonneg (by linarith)]
    rcases hdk with ⟨_, h⟩ | h | h <;> linarith

theorem abs_floor_sub (r : ℚ) : |(⌊r⌋ : ℚ) - r| = r - ⌊r⌋ := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le r))]

theorem abs_floor_add_one_sub (r : ℚ) : |(⌊r⌋ : ℚ) + 1 - r| = ⌊r⌋ + 1 - r :=
  abs_of_nonneg (by linarith [Int.lt_floor_add_one r])

/-- An integer other than ⌊r⌋ and ⌊r⌋ + 1 is at least 1 away from r. -/
theorem one_le_abs_int_sub (r : ℚ) (k : ℤ) (h1 : k ≠ ⌊r⌋) (h2 : k ≠ ⌊r⌋ + 1) :
    1 ≤ |(k : ℚ) - r| := by
  have f1 := Int.floor_le r
  have f2 := Int.lt_floor_add_one r
  rw [le_abs]
  rcases (by omega : k ≤ ⌊r⌋ - 1 ∨ ⌊r⌋ + 2 ≤ k) with h | h
  · right
    have : (k : ℚ) ≤ ⌊r⌋ - 1 := by exact_mod_cast h
    linarith
  · left
    have : (⌊r⌋ : ℚ) + 2 ≤ k := by exact_mod_cast h
    linarith

/-- roundHalfEven r is within ½ of r. -/
theorem rhe_dist_le (r : ℚ) : |(roundHalfEven r : ℚ) - r| ≤ 1 / 2 := by
  rcases le_or_gt (r - ⌊r⌋) (1 / 2) with h | h
  · have := rhe_closest r ⌊r⌋
    rw [abs_floor_sub] at this; linarith
  · have := rhe_closest r (⌊r⌋ + 1)
    push_cast at this
    rw [abs_floor_add_one_sub] at this; linarith

/-- A tie between roundHalfEven r and another integer happens only at a half-integer, and then
roundHalfEven r is even. -/
theorem rhe_tie_even (r : ℚ) (k : ℤ) (hk : k ≠ roundHalfEven r)
    (heq : |(k : ℚ) - r| = |(roundHalfEven r : ℚ) - r|) : roundHalfEven r % 2 = 0 := by
  have hB := rhe_dist_le r
  have hk2 : k = ⌊r⌋ ∨ k = ⌊r⌋ + 1 := by
    by_contra hc
    have := one_le_abs_int_sub r k (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))
    linarith
  unfold roundHalfEven at hk heq ⊢
  split_ifs at hk heq ⊢ with ha hb hc
  · exfalso
    rcases hk2 with h | h
    · exact hk h
    · rw [h] at heq; push_cast at heq
      rw [abs_floor_add_one_sub, abs_floor_sub] at heq; linarith
  · exfalso
    rcases hk2 with h | h
    · rw [h] at heq; push_cast at heq
      rw [abs_floor_add_one_sub, abs_floor_sub] at heq; linarith
    · exact hk h
  · exact hc
  · omega

theorem rhe_nonneg {r : ℚ} (hr : 0 ≤ r) : 0 ≤ roundHalfEven r := by
  have := Int.floor_nonneg.mpr hr
  unfold roundHalfEven; split_ifs <;> omega

/-! ## The decision -/

/-- The tail of Cox's Short, after dmin and dmax: Short.lean's `short_q` is this with dmin,
dmax and r = round(⟨X⟩) computed by uscale (`short_q_eq_short_pick`). -/
def short_pick (dmin dmax r : ℕ) (p : ℤ) : ℕ × ℤ :=
  if dmin ≤ dmax / 10 * 10 then trim_zeros (dmax / 10) (-(p - 1))
  else if dmin < dmax then (r, -p) else (dmin, -p)

/-- **The three cases of Short**, on the scaled window. -/
theorem short_pick_correct {L U X : ℚ} {c : Bool} {dmin dmax r : ℕ} (p : ℤ)
    (hw : U - L < 10) (hL : 1 ≤ L) (hU : U < 10 ^ 18)
    (hsmall : L ≤ 9 → 10 ≤ U → 19 / 2 < X)
    (hdm : ∀ n : ℤ, Win L U c n ↔ (dmin : ℤ) ≤ n ∧ n ≤ dmax)
    (hne : dmin ≤ dmax)
    (hr : (r : ℤ) = roundHalfEven X)
    (hround : dmin < dmax → Win L U c (roundHalfEven X)) :
    ShortestAt (Win L U c) X (short_pick dmin dmax r p).1
      ((short_pick dmin dmax r p).2 + p) := by
  have hWn : ∀ n : ℕ, Win L U c (n : ℚ) ↔ dmin ≤ n ∧ n ≤ dmax := by
    intro n
    have := hdm n
    push_cast at this
    rw [this]; omega
  have hWmin : Win L U c dmin := (hWn dmin).mpr ⟨le_rfl, hne⟩
  have hdmin1 : 1 ≤ dmin := by
    have := win_ge_one hL hWmin
    exact_mod_cast this
  have hdmaxU : (dmax : ℚ) ≤ U := (win_bounds ((hWn dmax).mpr ⟨hne, le_rfl⟩)).2
  unfold short_pick
  split_ifs with h1 h2
  · -- case 1: a multiple of 10 is valid
    set c0 := dmax / 10 with hc0
    have hc0pos : 0 < c0 := by omega
    have hc0lt : c0 < 10 ^ 17 := by
      have : (dmax : ℚ) < 10 ^ 18 := lt_of_le_of_lt hdmaxU hU
      have : dmax < 10 ^ 18 := by exact_mod_cast this
      omega
    have h17 : ¬ 10 ^ 17 ∣ c0 := fun h => by
      have := Nat.le_of_dvd hc0pos h; omega
    obtain ⟨hnz, hval, hpos, hexp⟩ := trim_zeros_spec c0 (-(p - 1)) hc0pos h17
    set Dt := (trim_zeros c0 (-(p - 1))).1
    set kt := (trim_zeros c0 (-(p - 1))).2
    have hY0 : (Dt : ℚ) * 10 ^ (kt + p) = 10 * c0 := by
      rw [← scale_mul_zpow, hval, mul_assoc, ← zpow_add₀ (by norm_num)]
      rw [show -(p - 1) + p = 1 by ring, zpow_one]; ring
    have hW0 : Win L U c ((Dt : ℚ) * 10 ^ (kt + p)) := by
      rw [hY0]; exact_mod_cast (hWn (10 * c0)).mpr ⟨by omega, by omega⟩
    have hκt : 1 ≤ kt + p := by omega
    refine ⟨hnz, hW0, ?_, ?_, ?_⟩
    · intro d' κ' hY
      exact (digits_of_ten hL hw hsmall hκt hnz hW0 hY).1
    · intro d' κ' hY hn
      rcases (digits_of_ten hL hw hsmall hκt hnz hW0 hY).2 hn with h | h
      · rw [h]
      · exact h.le
    · intro d' κ' hY hn heq hne'
      exfalso
      rcases (digits_of_ten hL hw hsmall hκt hnz hW0 hY).2 hn with h | h
      · exact hne' h
      · rw [heq] at h; exact lt_irrefl _ h
  · -- case 3: two or more valid integers, none a multiple of 10
    have hno : ∀ a : ℤ, ¬ Win L U c (10 * a) := by
      intro a ha
      have := (hdm (10 * a)).mp (by push_cast; exact ha)
      omega
    have hrW : Win L U c (r : ℚ) := by
      have := hround h2; rw [← hr] at this; exact_mod_cast this
    have hr10 : r % 10 ≠ 0 := by
      intro h
      apply hno (r / 10 : ℕ)
      have : (r : ℚ) = 10 * ((r / 10 : ℕ) : ℤ) := by
        push_cast
        have : r = 10 * (r / 10) := by omega
        exact_mod_cast this
      rwa [← this]
    simp only [neg_add_cancel]
    refine ⟨hr10, by rw [zpow_zero, mul_one]; exact hrW, ?_, ?_, ?_⟩
    · intro d' κ' hY; exact (digits_of_no_ten hL hno hrW hY).1
    · intro d' κ' hY hn
      have hκ := (digits_of_no_ten hL hno hrW hY).2 hn
      simp only [hκ, zpow_zero, mul_one]
      have := rhe_closest X d'
      rw [← hr] at this
      exact_mod_cast this
    · intro d' κ' hY hn heq hne'
      have hκ := (digits_of_no_ten hL hno hrW hY).2 hn
      simp only [hκ, zpow_zero, mul_one] at heq hne'
      have hne2 : (d' : ℤ) ≠ roundHalfEven X := by
        rw [← hr]; exact_mod_cast hne'
      have := rhe_tie_even X d' hne2 (by rw [← hr]; exact_mod_cast heq)
      rw [← hr] at this
      omega
  · -- case 2: one valid integer
    have hno : ∀ a : ℤ, ¬ Win L U c (10 * a) := by
      intro a ha
      have := (hdm (10 * a)).mp (by push_cast; exact ha)
      omega
    have hr10 : dmin % 10 ≠ 0 := by
      intro h
      apply hno (dmin / 10 : ℕ)
      have : (dmin : ℚ) = 10 * ((dmin / 10 : ℕ) : ℤ) := by
        push_cast
        have : dmin = 10 * (dmin / 10) := by omega
        exact_mod_cast this
      rwa [← this]
    simp only [neg_add_cancel]
    have huniq : ∀ (d' : ℕ) (κ' : ℤ), Win L U c (d' * 10 ^ κ') → ndigits d' = ndigits dmin →
        (d' : ℚ) * 10 ^ κ' = dmin * 10 ^ (0 : ℤ) := by
      intro d' κ' hY hn
      have hκ := (digits_of_no_ten hL hno hWmin hY).2 hn
      rw [hκ, zpow_zero, mul_one] at hY ⊢
      have := (hWn d').mp hY
      have : d' = dmin := by omega
      rw [this, mul_one]
    refine ⟨hr10, by rw [zpow_zero, mul_one]; exact hWmin, ?_, ?_, ?_⟩
    · intro d' κ' hY; exact (digits_of_no_ten hL hno hWmin hY).1
    · intro d' κ' hY hn; rw [huniq d' κ' hY hn]
    · intro d' κ' hY hn _ hne'
      exact absurd (huniq d' κ' hY hn) hne'

end Uscale
