/-
Cox's FixedWidth at the exact level, and its correctness (docs/PROOF.md, `fixed_correct`).

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", section
"Fixed-Width Printing" (fpfmt/fpfmt.go:96–110):

    func FixedWidth(f float64, n int) (d uint64, p int) {   // n <= 18
        m, e := unpack64(f)
        p = n - 1 - log10Pow2(e+63)
        u := uscale(m, prescale(e, p, log2Pow10(p)))
        d = u.round()
        if d >= uint64pow10[n] { d, p = u.div(10).round(), p-1 }
        return d, -p
    }

What it proves:
1. `fixed_width_q_correct`: for m · 2^e with 2^63 ≤ m < 2^64 and any n ≥ 1, `fixed_width_q`
   returns (d, k) with 10^(n−1) ≤ d < 10^n and d · 10^k = roundAt v s · 10^s, where
   v = m · 2^e and s = sigPlace v n: v correctly rounded to n significant digits, ties to even.
2. `fixed_correct_q`: with Unpack.lean's `unpack64`, this is Spec.lean's `FixedCorrect`.
3. `fixed_correct_of_eq`: any printer that agrees with it on positive finite patterns and
   1 ≤ n ≤ 18 meets `FixedCorrect`. That is the glue for the C twin, once the word-level
   uscale (Fast.lean) is shown equal to uscaleQ and log10_pow2 to Int.log (Logs.lean).

Cox's argument, made exact. With L = ⌊log₁₀ 2^(e+63)⌋ and p = n − 1 − L, the scaled value
x = v · 10^p satisfies 10^(n−1) ≤ x < 2 · 10^n, because 2^(e+63) ≤ v < 2^(e+64). The true
exponent j = ⌊log₁₀ v⌋ is L or L + 1.
- j = L + 1: p is one too big, x ≥ 10^n, so d = round(x) ≥ 10^n and the code divides by 10.
  round(x / 10) is v rounded at 10^(1−p) = 10^s, and it is below 2 · 10^(n−1) + 1 ≤ 10^n.
- j = L: x < 10^n. Either round(x) < 10^n, and that is the answer, or round(x) = 10^n (the
  rollover of 99…9), and then x ≥ 10^n − ½, so round(x / 10) = 10^(n−1) stands for the same
  value 10^n · 10^(−p).
Both cases go through the same division, `u_div`, whose sticky bit makes round(⟨x⟩ / 10)
the correct rounding of x / 10 (UnroundedOps.lean, `u_div_unrounded`).

Relies on: `uscaleQ` (Unrounded.lean); `u_round`, `u_div` and their meaning
`u_round_unrounded`, `u_div_unrounded` (UnroundedOps.lean); the roundHalfEven lemmas of
Rnd64.lean; `unpack64_correct` (Unpack.lean).

Where it departs from Cox: uscale is the exact `uscaleQ`, and log10Pow2(e + 63) is
Int.log 10 (2^(e+63)), its exact value (Logs.lean proves `log10_pow2` equal to it on
[−1650, 1650] ⊇ [−1074, 1023]). The bound n ≤ 18 only keeps d in a uint64 and the fast
uscale in range; the exact statement needs n ≥ 1 only.
-/
import Uscale.UnroundedOps
import Uscale.Unpack
import Uscale.Rnd64

namespace Uscale

/-- FixedWidth with the exact uscale and the exact ⌊log₁₀ 2^(e+63)⌋, on m · 2^e with m
left-justified (2^63 ≤ m < 2^64). Returns (d, k) for d · 10^k. -/
def fixed_width_q (m : ℕ) (e : ℤ) (n : ℕ) : ℕ × ℤ :=
  let p : ℤ := n - 1 - Int.log 10 ((2 : ℚ) ^ (e + 63))
  let u := (uscaleQ m e p).toNat
  let d := u_round u
  if 10 ^ n ≤ d then (u_round (u_div u 10), -(p - 1)) else (d, -p)

/-- **FixedWidth is correct**, at the exact level: n significant digits of v = m · 2^e,
correctly rounded, ties to even. -/
theorem fixed_width_q_correct {m : ℕ} {e : ℤ} {n : ℕ} (hm1 : 2 ^ 63 ≤ m) (hm2 : m < 2 ^ 64)
    (hn : 1 ≤ n) :
    10 ^ (n - 1) ≤ (fixed_width_q m e n).1 ∧ (fixed_width_q m e n).1 < 10 ^ n ∧
      ((fixed_width_q m e n).1 : ℚ) * 10 ^ (fixed_width_q m e n).2 =
        roundAt ((m : ℚ) * 2 ^ e) (sigPlace ((m : ℚ) * 2 ^ e) n) *
          10 ^ sigPlace ((m : ℚ) * 2 ^ e) n := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set v : ℚ := (m : ℚ) * 2 ^ e with hv
  set L := Int.log 10 ((2 : ℚ) ^ (e + 63)) with hL
  set p : ℤ := ((n + 1 : ℕ) : ℤ) - 1 - L with hp
  set x : ℚ := v * 10 ^ p with hx
  set A : ℚ := 10 ^ n with hA
  have hApos : 0 < A := by positivity
  have h10p : (0 : ℚ) < 10 ^ p := zpow_pos (by norm_num) _
  have h2pos : (0 : ℚ) < 2 ^ (e + 63) := zpow_pos (by norm_num) _
  have h2e : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) _
  -- 10^L ≤ 2^(e+63) < 10^(L+1)
  have hL1 : (10 : ℚ) ^ L ≤ 2 ^ (e + 63) := by
    have := Int.zpow_log_le_self (b := 10) (by norm_num) h2pos
    exact_mod_cast this
  have hL2 : (2 : ℚ) ^ (e + 63) < 10 ^ (L + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 10) (by norm_num) ((2 : ℚ) ^ (e + 63))
    exact_mod_cast this
  -- 2^(e+63) ≤ v < 2 · 2^(e+63)
  have hsplit : (2 : ℚ) ^ (e + 63) = 2 ^ e * 2 ^ 63 := by
    rw [zpow_add₀ (by norm_num)]; norm_num
  have hv1 : (2 : ℚ) ^ (e + 63) ≤ v := by
    have : (2 : ℚ) ^ 63 ≤ m := by exact_mod_cast hm1
    rw [hsplit, hv]; nlinarith
  have hv2 : v < 2 * 2 ^ (e + 63) := by
    have : (m : ℚ) < 2 ^ 64 := by exact_mod_cast hm2
    rw [hsplit, hv]; nlinarith
  have hvpos : 0 < v := lt_of_lt_of_le h2pos hv1
  -- the scaled value: 10^n ≤ x < 20 · 10^n
  have hLp : (10 : ℚ) ^ L * 10 ^ p = A := by
    rw [← zpow_add₀ (by norm_num), hA, ← zpow_natCast]; congr 1; rw [hp]; push_cast; ring
  have hx1 : A ≤ x := by
    rw [← hLp, hx]; exact mul_le_mul_of_nonneg_right (hL1.trans hv1) h10p.le
  have hx2 : x < 20 * A := by
    have e1 : (10 : ℚ) ^ (L + 1) = 10 * 10 ^ L := by rw [zpow_add_one₀ (by norm_num)]; ring
    have : x < 2 * 10 ^ (L + 1) * 10 ^ p := by
      rw [hx]; exact mul_lt_mul_of_pos_right (by linarith) h10p
    rw [e1] at this; nlinarith
  have hx0 : 0 ≤ x := by linarith
  -- what the code computes
  have hu : uscaleQ m e p = unrounded x := by
    unfold uscaleQ; rw [hx, hv]
  have hd : (u_round (uscaleQ m e p).toNat : ℤ) = roundHalfEven x := by
    rw [hu]; exact u_round_unrounded hx0
  have hd' : (u_round (u_div (uscaleQ m e p).toNat 10) : ℤ) = roundHalfEven (x / 10) := by
    rw [hu, u_div_unrounded hx0 (by norm_num)]
    have := u_round_unrounded (z := x / ((10 : ℕ) : ℚ)) (by positivity)
    push_cast at this ⊢
    exact this
  -- the place of the n-th digit
  have hj : Int.log 10 v = L ∨ Int.log 10 v = L + 1 := by
    have a : L ≤ Int.log 10 v := by
      rw [hL]; exact Int.log_mono_right h2pos hv1
    have b : Int.log 10 v < L + 2 := by
      rw [← Int.lt_zpow_iff_log_lt (by norm_num) hvpos]
      have e2 : (10 : ℚ) ^ (L + 2) = 10 * 10 ^ (L + 1) := by
        rw [show L + 2 = L + 1 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
      push_cast; rw [e2]; linarith
    omega
  have hsig : sigPlace v ((n + 1 : ℕ) : ℤ) = Int.log 10 v - n := by
    unfold sigPlace; push_cast; ring
  have hround0 : roundAt v (-p) = roundHalfEven x := by
    unfold roundAt; rw [zpow_neg, div_inv_eq_mul]
  have hround1 : roundAt v (1 - p) = roundHalfEven (x / 10) := by
    unfold roundAt
    rw [zpow_sub₀ (by norm_num), zpow_one, hx]; congr 1; field_simp
  -- the code
  unfold fixed_width_q
  simp only
  rw [← hp]
  set D := roundHalfEven x
  set D' := roundHalfEven (x / 10)
  have hDx := (roundHalfEven_bounds x).2
  by_cases hc : 10 ^ (n + 1) ≤ u_round (uscaleQ m e p).toNat
  · rw [ite_eq_left hc]
    simp only
    -- the branch: D ≥ 10^(n+1), so x ≥ 10A − ½, so A ≤ D' ≤ 2A
    have hc' : 10 * A ≤ D := by
      have : ((10 ^ (n + 1) : ℕ) : ℤ) ≤ (u_round (uscaleQ m e p).toNat : ℤ) := by
        exact_mod_cast hc
      rw [hd] at this
      have : ((10 ^ (n + 1) : ℕ) : ℚ) ≤ (D : ℚ) := by exact_mod_cast this
      rw [hA]; push_cast at this; rw [pow_succ] at this; linarith
    have hlo : (A : ℚ) ≤ D' := by
      have hA' : A = ((10 ^ n : ℕ) : ℤ) := by rw [hA]; push_cast; rfl
      rw [hA']
      exact_mod_cast le_roundHalfEven_of_lt (by rw [← hA']; linarith)
    have hhi : (D' : ℚ) ≤ 2 * A := by
      have hA' : 2 * A = ((2 * 10 ^ n : ℕ) : ℤ) := by rw [hA]; push_cast; rfl
      rw [hA']
      exact_mod_cast roundHalfEven_le_of_lt (by rw [← hA']; linarith)
    have hcast : ((u_round (u_div (uscaleQ m e p).toNat 10) : ℕ) : ℚ) = D' := by
      rw [← hd']; rfl
    refine ⟨?_, ?_, ?_⟩
    · have : ((10 ^ n : ℕ) : ℚ) ≤ ((u_round (u_div (uscaleQ m e p).toNat 10) : ℕ) : ℚ) := by
        rw [hcast]; push_cast; exact hlo
      exact_mod_cast this
    · have : ((u_round (u_div (uscaleQ m e p).toNat 10) : ℕ) : ℚ) < ((10 ^ (n + 1) : ℕ) : ℚ) := by
        rw [hcast]; push_cast; rw [pow_succ]; rw [hA] at hhi hApos; linarith
      exact_mod_cast this
    · rw [hcast, hsig]
      rcases hj with hj | hj
      · -- rollover: D = 10^(n+1), D' = 10^n
        have hxlt : x < 10 * A := by
          have : v < 10 ^ (L + 1) := by
            rw [← hj]; exact_mod_cast Int.lt_zpow_succ_log_self (b := 10) (by norm_num) v
          have e1 : (10 : ℚ) ^ (L + 1) = 10 * 10 ^ L := by
            rw [zpow_add_one₀ (by norm_num)]; ring
          rw [hx, ← hLp]; rw [e1] at this; nlinarith
        have hD : D = ((10 ^ (n + 1) : ℕ) : ℤ) := by
          have h1 : D ≤ ((10 ^ (n + 1) : ℕ) : ℤ) :=
            roundHalfEven_le_of_lt (by push_cast; rw [pow_succ]; rw [hA] at hxlt; linarith)
          have h2 : ((10 ^ (n + 1) : ℕ) : ℤ) ≤ D := by
            have : ((10 ^ (n + 1) : ℕ) : ℚ) ≤ (D : ℚ) := by
              push_cast; rw [pow_succ]; rw [hA] at hc'; linarith
            exact_mod_cast this
          omega
        have hD' : D' = ((10 ^ n : ℕ) : ℤ) := by
          have h1 : D' ≤ ((10 ^ n : ℕ) : ℤ) :=
            roundHalfEven_le_of_lt (by push_cast; rw [← hA]; linarith)
          have h2 : ((10 ^ n : ℕ) : ℤ) ≤ D' := by
            have : ((10 ^ n : ℕ) : ℚ) ≤ (D' : ℚ) := by push_cast; rw [← hA]; exact hlo
            exact_mod_cast this
          omega
        rw [hj, show L - (n : ℤ) = -p by rw [hp]; push_cast; ring, hround0]
        change (D' : ℚ) * 10 ^ (-(p - 1)) = (D : ℚ) * 10 ^ (-p)
        rw [hD, hD', neg_sub, zpow_sub₀ (by norm_num), zpow_neg, zpow_one]
        push_cast
        field_simp
        ring
      · rw [hj, show L + 1 - (n : ℤ) = 1 - p by rw [hp]; push_cast; ring, hround1, neg_sub]
  · rw [ite_eq_right hc]
    simp only
    have hc' : (D : ℚ) < 10 * A := by
      have : (u_round (uscaleQ m e p).toNat : ℤ) < ((10 ^ (n + 1) : ℕ) : ℤ) := by
        exact_mod_cast (lt_of_not_ge hc)
      rw [hd] at this
      have : (D : ℚ) < ((10 ^ (n + 1) : ℕ) : ℚ) := by exact_mod_cast this
      rw [hA]; push_cast at this; rw [pow_succ] at this; linarith
    have hlo : (A : ℚ) ≤ D := by
      have hA' : A = ((10 ^ n : ℕ) : ℤ) := by rw [hA]; push_cast; rfl
      rw [hA']
      exact_mod_cast le_roundHalfEven_of_lt (by rw [← hA']; linarith)
    have hcast : ((u_round (uscaleQ m e p).toNat : ℕ) : ℚ) = D := by
      rw [← hd]; rfl
    refine ⟨?_, ?_, ?_⟩
    · have : ((10 ^ n : ℕ) : ℚ) ≤ ((u_round (uscaleQ m e p).toNat : ℕ) : ℚ) := by
        rw [hcast]; push_cast; exact hlo
      exact_mod_cast this
    · exact lt_of_not_ge hc
    · rw [hcast, hsig]
      rcases hj with hj | hj
      · rw [hj, show L - (n : ℤ) = -p by rw [hp]; push_cast; ring, hround0]
      · -- p one too big would give D ≥ 10^(n+1)
        exfalso
        have : 10 * A ≤ x := by
          have h1 : (10 : ℚ) ^ (L + 1) ≤ v := by
            rw [← hj]; exact_mod_cast Int.zpow_log_le_self (b := 10) (by norm_num) hvpos
          have e1 : (10 : ℚ) ^ (L + 1) = 10 * 10 ^ L := by
            rw [zpow_add_one₀ (by norm_num)]; ring
          rw [hx, ← hLp]; rw [e1] at h1; nlinarith
        have h2 : ((10 ^ (n + 1) : ℕ) : ℤ) ≤ D :=
          le_roundHalfEven_of_lt (by push_cast; rw [pow_succ]; rw [hA] at this; linarith)
        have : ((10 ^ (n + 1) : ℕ) : ℚ) ≤ (D : ℚ) := by exact_mod_cast h2
        push_cast at this; rw [pow_succ] at this; rw [hA] at hc'; linarith

/-- With unpack64, the exact FixedWidth meets `FixedCorrect`. -/
theorem fixed_correct_q :
    FixedCorrect (fun b n => fixed_width_q (unpack64 b).1 (unpack64 b).2 n) := by
  intro b _ _ hm n hn1 _
  obtain ⟨h1, h2, h3⟩ := unpack64_correct hm
  have := fixed_width_q_correct (e := (unpack64 b).2) h1 h2 hn1
  rw [h3] at this
  exact this

/-- Any printer that agrees with the exact FixedWidth on positive finite patterns and
1 ≤ n ≤ 18 meets `FixedCorrect`. -/
theorem fixed_correct_of_eq (fixed : ℕ → ℕ → ℕ × ℤ)
    (h : ∀ b, b < 2 ^ 63 → expField b < 2047 → 0 < mant b → ∀ n : ℕ, 1 ≤ n → n ≤ 18 →
      fixed b n = fixed_width_q (unpack64 b).1 (unpack64 b).2 n) :
    FixedCorrect fixed := by
  intro b hb hE hm n hn1 hn2
  rw [h b hb hE hm n hn1 hn2]
  exact fixed_correct_q b hb hE hm n hn1 hn2

end Uscale
