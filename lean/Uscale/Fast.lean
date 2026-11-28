/-
The twin of Cox's optimized 64-bit uscale, and its proof (docs/PROOF.md#theorem-map).

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", sections
"Fast, Accurate Scaling" (`prescale`) and "Omit Needless Multiplications" (`uscale`,
fpfmt/fpfmt.go:292–310):

    func prescale(e, p, lp int) scaler {
        return scaler{pm: pow10Tab[p-pow10Min], s: -(e + lp + 3)}
    }
    func uscale(x uint64, c scaler) unrounded {
        hi, mid := bits.Mul64(x, c.pm.hi)
        sticky := uint64(1)
        if hi&(1<<(c.s&63)-1) == 0 {
            mid2, _ := bits.Mul64(x, c.pm.lo)
            sticky = bool2[uint64](mid-mid2 > 1)
            hi -= bool2[uint64](mid < mid2)
        }
        return unrounded(hi>>c.s | sticky)
    }

with the table entry pm = hi · 2^64 − lo (FastTable.lean).

What it proves. `uscale_correct`: for 2^62 ≤ x < 2^64 with 2^9 ∣ x, |p| ≤ 400,
lp = pe p + 127 (= ⌊log₂ 10^p⌋) and 1 ≤ s = −(e + lp + 3) ≤ 63,
  uscale x (prescale e p lp) = uscaleQ x e p = ⟨x · 2^e · 10^p⟩,
the exact unrounded value, as an integer. Those are all the inputs Short and FixedWidth give
it: `fast_input_mant`, `fast_input_sub_half`, `fast_input_add_half` and `fast_input_skewed`
below cover x = m, max and min; FastRange.lean checks p ∈ [−308, 341] (the C table's range,
inside |p| ≤ 400) and the s range for every e and n they use, and restates the theorem with
lp = log2_pow10 p (`uscale_correct_of_shiftOk`).
For |p| ≤ 27 any x < 2^64 and 0 ≤ s ≤ 63 will do (`uscale_correct_small`).

How. Write P = x · pm, the exact 192-bit product, and N = s + 129 = −e − pe − 1, so the
result's ½ bit is bit N of P (P / 2^N is about 2 · x · 2^e · 10^p). Then:
1. `uscale_word`, plain arithmetic on ℕ: if R = P mod 2^N satisfies R ≠ 2^64 and
   R + 2^64 ≤ 2^N, the word code returns 2 · ⌊P / 2^N⌋ + (R ≥ 2^64), the unrounded value
   of P / 2^N with the low 64 bits of P discarded. The fast path (low s bits of hi not all
   zero) needs neither condition. On the slow path the fix-up differs from an exact 192-bit
   subtraction in two cases only: it ignores the borrow out of the low word of x · lo, which
   changes the result when mid = mid2 and R > 2^N − 2^64; and it reads mid − mid2 = 1 as "no
   sticky", which is wrong when R = 2^64 exactly. (It also never looks at the low s bits of
   the decremented hi, which are all ones; that is harmless, because then mid − mid2 wraps to
   at least 2, as x · lo < (2^64 − 1) · 2^64.)
2. `uscale_eq_of_inner`: that value is uscaleQ when the result is exact, or when
   2^64 < R ≤ 2^N − 2^64 (`Inner`). This is Cox's carry argument with a fixed 64-bit
   bottom: P = x · pmℝ + ε with 0 ≤ ε < x < 2^64.
3. `Inner` for inexact results, by power: the kernel check of FastTable.lean for
   28 ≤ |p| ≤ 400; the spacing argument of SmallPow.lean (`lowR_spacing`) for |p| ≤ 27.

Relies on: Scale.lean (`scaleR_correct`, Lemma 1), Carry.lean (`lowR_eq`, `lowR_bounds`,
`prod_bounds`), SmallPow.lean (`lowR_spacing`), Pow10.lean, Table.lean (`pmNat_eq`),
FastTable.lean (hi and lo, `checkFast`). Not Theorem 1 itself.

Where it departs from Cox.
* Words are natural numbers below 2^64. A uint64 subtraction is `sub64` (mod 2^64), a
  bits.Mul64 is `uscale_mul64`. The shift count is an integer, as in Go; `s & 63` is s mod 64,
  which is what & 63 does on a two's complement int.
* Cox's proof covers the unoptimized uscale (sticky from middle ≠ 0, discarding bits(x) bits)
  and says the optimized fix-up "has the same effect". It does, on these inputs, but not by
  Theorem 1's middle ≠ 1 alone: it also needs the upper bound R ≤ 2^N − 2^64, checked here.
* The word code discards 64 bits of P even when x has 63 bits (Short's min for a power of
  two). The model here does the same, so no bits(x) appears.
* lp is an argument with the hypothesis lp = pe p + 127. Logs.lean proves that
  `log2_pow10 p` satisfies it (`pe_eq_log2_pow10`).
-/
import Uscale.FastTable
import Uscale.SmallPow

namespace Uscale

/-! ## The twins -/

/-- Go's bits.Mul64(a, b): the 128-bit product as (high word, low word).
Lean twin of `uscale_mul64` (c/uscale_mul.h), which returns the high word and stores the low
one. -/
def uscale_mul64 (a b : ℕ) : ℕ × ℕ := (a * b / 2 ^ 64, a * b % 2 ^ 64)

/-- a − b on 64-bit words, wrapping around: (a − b) mod 2^64, for a, b < 2^64. -/
def sub64 (a b : ℕ) : ℕ := (a + 2 ^ 64 - b) % 2 ^ 64

/-- Cox's `scaler`: the table entry for 10^p as pm = hi · 2^64 − lo, and the shift s. -/
structure Scaler where
  hi : ℕ
  lo : ℕ
  s : ℤ

/-- Cox's `prescale(e, p, lp)`, with lp = ⌊log₂ 10^p⌋. The C reads hi and lo from
`uscale_pow10[p - USCALE_POW10_MIN]`. -/
def prescale (e p lp : ℤ) : Scaler := ⟨pmHi p, pmLo p, -(e + lp + 3)⟩

/-- Cox's optimized `uscale(x, c)`, line by line. `1 <<< k - 1` is Go's `1<<k-1`, that is
(1 << k) − 1, and `hi &&& (2^k − 1)` is hi mod 2^k. -/
def uscale (x : ℕ) (c : Scaler) : ℕ :=
  let hi := (uscale_mul64 x c.hi).1
  let mid := (uscale_mul64 x c.hi).2
  if hi &&& ((1 <<< (c.s % 64).toNat) - 1) = 0 then
    let mid2 := (uscale_mul64 x c.lo).1
    let sticky := if 1 < sub64 mid mid2 then 1 else 0
    sub64 hi (if mid < mid2 then 1 else 0) >>> c.s.toNat ||| sticky
  else
    hi >>> c.s.toNat ||| 1

/-! ## Small facts about words -/

/-- m OR b, for a bit b: the low bit becomes (m mod 2) OR b. -/
theorem lor_bit (m b : ℕ) (hb : b < 2) : m ||| b = 2 * (m / 2) + (m % 2 ||| b) := by
  have h1 : m = 2 ^ 1 * (m / 2) + m % 2 := by omega
  have h2 := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := m % 2) (Nat.mod_lt _ (by norm_num))
    (m / 2)
  have h3 := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := m % 2 ||| b) (by
    have : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases (m % 2) <;> interval_cases b <;> decide) (m / 2)
  conv_lhs => rw [h1, h2, Nat.lor_assoc]
  rw [← h3]

theorem lor_one (m : ℕ) : m ||| 1 = 2 * (m / 2) + 1 := by
  rw [lor_bit m 1 (by norm_num)]
  have : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 2) <;> rfl

/-- Splitting P = a · 2^128 + r at bit n + 129: the quotient comes from a alone, and the
remainder is a's low n + 1 bits above r. -/
theorem split128 {P a r : ℕ} (n : ℕ) (h : P = a * 2 ^ 128 + r) (hr : r < 2 ^ 128) :
    P / 2 ^ (n + 129) = a / 2 ^ (n + 1) ∧ P % 2 ^ (n + 129) = a % 2 ^ (n + 1) * 2 ^ 128 + r := by
  have hq : P / 2 ^ 128 = a := by omega
  have hm : P % 2 ^ 128 = r := by omega
  have hpow : (2 : ℕ) ^ (n + 129) = 2 ^ 128 * 2 ^ (n + 1) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, hq, Nat.mod_mul, hm, hq]
  exact ⟨rfl, by ring⟩

/-- If k does not divide n, then n − 1 and n have the same quotient by k. -/
theorem pred_div_of_mod_ne_zero {n k : ℕ} (h : n % k ≠ 0) : (n - 1) / k = n / k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 := Nat.div_add_mod n k
  have h2 := Nat.mod_lt n hk
  have := (Nat.div_mod_unique hk (a := n - 1) (d := n / k) (c := n % k - 1)).mpr
    ⟨by omega, by omega⟩
  exact this.1

/-- If K · q = 2K · u + v + 1 with v + 1 < 2K, then q is odd: q = 2u + 1. -/
theorem odd_of_pred_split {K q u v : ℕ} (hK : 0 < K) (h : K * q = 2 * K * u + (v + 1))
    (hv : v + 1 < 2 * K) : q = 2 * u + 1 := by
  have hd : K ∣ v + 1 := by
    have h1 : K ∣ 2 * K * u := ⟨2 * u, by ring⟩
    have h2 : K ∣ 2 * K * u + (v + 1) := h ▸ dvd_mul_right K q
    exact (Nat.dvd_add_right h1).mp h2
  obtain ⟨w, hw⟩ := hd
  have hq : q = 2 * u + w := by
    apply Nat.eq_of_mul_eq_mul_left hK
    rw [h, hw]
    ring
  have hw2 : w < 2 := Nat.lt_of_mul_lt_mul_left (a := K) (by rw [← hw]; linarith)
  have hw1 : w ≠ 0 := by
    rintro rfl
    simp at hw
  omega

/-! ## Step 1: what the word code computes -/

/-- The word code, on its four words: x · H = hi0 · 2^64 + mid0 and
x · L = mid2 · 2^64 + lo2, so P + x · L = x · H · 2^64 reads
P + mid2 · 2^64 + lo2 = hi0 · 2^128 + mid0 · 2^64. -/
theorem word_core {P hi0 mid0 mid2 lo2 n : ℕ} (hmid0 : mid0 < 2 ^ 64) (hlo2 : lo2 < 2 ^ 64)
    (hmid2 : mid2 + 2 ≤ 2 ^ 64) (hA : hi0 * 2 ^ 64 + mid0 < 2 ^ 128)
    (hP : P + (mid2 * 2 ^ 64 + lo2) = (hi0 * 2 ^ 64 + mid0) * 2 ^ 64)
    (h1 : P % 2 ^ (n + 129) ≠ 2 ^ 64)
    (h2 : P % 2 ^ (n + 129) + 2 ^ 64 ≤ 2 ^ (n + 129)) :
    (if hi0 % 2 ^ n = 0 then
        sub64 hi0 (if mid0 < mid2 then 1 else 0) / 2 ^ n |||
          if 1 < sub64 mid0 mid2 then 1 else 0
      else hi0 / 2 ^ n ||| 1)
      = 2 * (P / 2 ^ (n + 129)) + if 2 ^ 64 ≤ P % 2 ^ (n + 129) then 1 else 0 := by
  have hhi0 : hi0 < 2 ^ 64 := by omega
  -- P = hi0 · 2^128 + mid0 · 2^64 − mid2 · 2^64 − lo2.
  have hPe : P + mid2 * 2 ^ 64 + lo2 = hi0 * 2 ^ 128 + mid0 * 2 ^ 64 := by omega
  have hpos : (0 : ℕ) < 2 ^ n := by positivity
  have hpow1 : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  by_cases hfast : hi0 % 2 ^ n = 0
  · rw [ite_eq_left hfast]
    by_cases hlt : mid0 < mid2
    · -- Slow path, mid < mid2: hi is decremented and the sticky bit is set.
      have hsub1 : sub64 hi0 1 = hi0 - 1 := by unfold sub64; omega
      have hsub2 : 1 < sub64 mid0 mid2 := by unfold sub64; omega
      rw [ite_eq_left hlt, ite_eq_left hsub2, hsub1, lor_one, Nat.div_div_eq_div_mul, ← pow_succ]
      obtain ⟨hq, hr⟩ := split128 (P := P) (a := hi0 - 1)
        (r := 2 ^ 128 + mid0 * 2 ^ 64 - mid2 * 2 ^ 64 - lo2) n (by omega) (by omega)
      rw [hq, hr, ite_eq_left (by omega)]
    · -- Slow path, mid ≥ mid2: hi is kept.
      have hsub1 : sub64 hi0 0 = hi0 := by unfold sub64; omega
      have hsub2 : sub64 mid0 mid2 = mid0 - mid2 := by unfold sub64; omega
      rw [ite_eq_right hlt, hsub1, hsub2]
      -- hi0 = 2^n · q.
      obtain ⟨q, hq⟩ : ∃ q, hi0 = 2 ^ n * q :=
        ⟨hi0 / 2 ^ n, by have := Nat.div_add_mod hi0 (2 ^ n); omega⟩
      have hdivq : hi0 / 2 ^ n = q := by rw [hq, Nat.mul_div_cancel_left _ hpos]
      rw [hdivq]
      by_cases hlow : lo2 ≤ (mid0 - mid2) * 2 ^ 64
      · -- P = hi0 · 2^128 + r with r = (mid0 − mid2) · 2^64 − lo2.
        obtain ⟨hq', hr'⟩ := split128 (P := P) (a := hi0) (r := (mid0 - mid2) * 2 ^ 64 - lo2)
          n (by omega) (by omega)
        have hdiv : hi0 / 2 ^ (n + 1) = q / 2 := by
          rw [hq, hpow1, Nat.mul_div_mul_left _ _ hpos]
        have hmod : hi0 % 2 ^ (n + 1) = 2 ^ n * (q % 2) := by
          rw [hq, hpow1, Nat.mul_mod_mul_left]
        rw [hr', hmod] at h1
        rw [hq', hr', hdiv, hmod]
        have hb : (if 1 < mid0 - mid2 then 1 else 0) < 2 := by split_ifs <;> norm_num
        rw [lor_bit q _ hb]
        rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2 <;> rw [hq2] at h1 ⊢
        · -- q even: the sticky bit is mid0 − mid2 > 1, and R = r.
          simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.zero_or] at h1 ⊢
          have hs : (if 1 < mid0 - mid2 then 1 else 0)
              = (if 2 ^ 64 ≤ (mid0 - mid2) * 2 ^ 64 - lo2 then 1 else 0) := by
            split_ifs <;> omega
          rw [hs]
        · -- q odd: both sticky bits are 1.
          have hK : 2 ^ 64 ≤ 2 ^ n * 1 * 2 ^ 128 := by
            have : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
            calc 2 ^ 64 ≤ 1 * 1 * 2 ^ 128 := by norm_num
              _ ≤ 2 ^ n * 1 * 2 ^ 128 := by gcongr
          have hR : 2 ^ 64 ≤ 2 ^ n * 1 * 2 ^ 128 + ((mid0 - mid2) * 2 ^ 64 - lo2) :=
            le_trans hK (Nat.le_add_right _ _)
          rw [ite_eq_left hR]
          split_ifs <;> rfl
      · -- mid0 = mid2 and lo2 > 0: P = (hi0 − 1) · 2^128 + (2^128 − lo2).
        have hz : mid0 = mid2 := by
          rcases Nat.lt_or_ge mid2 mid0 with h | h
          · exfalso
            have : 1 * 2 ^ 64 ≤ (mid0 - mid2) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
            omega
          · omega
        subst hz
        have hlo0 : 0 < lo2 := by
          rw [Nat.sub_self, Nat.zero_mul] at hlow
          omega
        have hhi1 : 1 ≤ hi0 := by omega
        rw [ite_eq_right (by omega), Nat.or_zero]
        obtain ⟨hq', hr'⟩ := split128 (P := P) (a := hi0 - 1) (r := 2 ^ 128 - lo2) n
          (by omega) (by omega)
        rw [hq', hr', ite_eq_left (by omega)]
        rw [hr'] at h2
        -- q is odd, or R would be 2^N − lo2 > 2^N − 2^64.
        have hsplit := Nat.div_add_mod (hi0 - 1) (2 ^ (n + 1))
        have hvlt := Nat.mod_lt (hi0 - 1) (by positivity : 0 < 2 ^ (n + 1))
        generalize (hi0 - 1) / 2 ^ (n + 1) = u at hsplit ⊢
        generalize (hi0 - 1) % 2 ^ (n + 1) = v at hsplit hvlt h2
        have hN : (2 : ℕ) ^ (n + 129) = 2 ^ n * 2 * 2 ^ 128 := by
          rw [← hpow1, ← pow_add]
        rw [hN] at h2
        rw [hpow1] at hsplit hvlt
        have hK1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        generalize 2 ^ n = K at hq hsplit hvlt h2 hK1 hpos
        subst hq
        refine odd_of_pred_split (v := v) hpos ?_ ?_
        · rw [Nat.mul_comm 2 K]; omega
        · rw [Nat.mul_comm 2 K]; omega
  · -- Fast path: the low n bits of hi0 are not all zero.
    rw [ite_eq_right hfast, lor_one, Nat.div_div_eq_div_mul, ← pow_succ]
    have hne : hi0 % 2 ^ (n + 1) ≠ 0 := by
      intro h0
      apply hfast
      have := Nat.mod_mod_of_dvd hi0 (pow_dvd_pow 2 (Nat.le_succ n))
      rw [← this, h0, Nat.zero_mod]
    by_cases hc : mid2 * 2 ^ 64 + lo2 ≤ mid0 * 2 ^ 64
    · obtain ⟨hq, hr⟩ := split128 (P := P) (a := hi0)
        (r := mid0 * 2 ^ 64 - (mid2 * 2 ^ 64 + lo2)) n (by omega) (by omega)
      rw [hq, hr, ite_eq_left]
      have : 1 * 2 ^ 128 ≤ hi0 % 2 ^ (n + 1) * 2 ^ 128 := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hhi1 : 1 ≤ hi0 := by
        rcases Nat.eq_zero_or_pos hi0 with h0 | h0
        · rw [h0] at hne; simp at hne
        · exact h0
      obtain ⟨hq, hr⟩ := split128 (P := P) (a := hi0 - 1)
        (r := 2 ^ 128 + mid0 * 2 ^ 64 - (mid2 * 2 ^ 64 + lo2)) n (by omega) (by omega)
      rw [hq, hr, ite_eq_left (by omega), pred_div_of_mod_ne_zero hne]


/-- **The word code.** With pm = H · 2^64 − L, P = x · pm, 0 ≤ s ≤ 63 and N = s + 129, if
R = P mod 2^N satisfies R ≠ 2^64 and R + 2^64 ≤ 2^N, then uscale returns
2 · ⌊P / 2^N⌋ + (R ≥ 2^64). -/
theorem uscale_word {x H L P : ℕ} {s : ℤ} (hx : x < 2 ^ 64) (hH : H < 2 ^ 64)
    (hL : L < 2 ^ 64) (hs0 : 0 ≤ s) (hs : s < 64) (hP : P + x * L = x * H * 2 ^ 64)
    (h1 : P % 2 ^ (s.toNat + 129) ≠ 2 ^ 64)
    (h2 : P % 2 ^ (s.toNat + 129) + 2 ^ 64 ≤ 2 ^ (s.toNat + 129)) :
    uscale x ⟨H, L, s⟩
      = 2 * (P / 2 ^ (s.toNat + 129)) + if 2 ^ 64 ≤ P % 2 ^ (s.toNat + 129) then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n := ⟨s.toNat, by omega⟩
  have hmask : ((n : ℤ) % 64).toNat = n := by omega
  unfold uscale
  simp only [uscale_mul64, hmask, Int.toNat_natCast, Nat.shiftLeft_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp only [Int.toNat_natCast] at h1 h2
  have hA : x * H < 2 ^ 128 := by
    calc x * H < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hH
      _ = 2 ^ 128 := by norm_num
  have hB : x * L ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  exact word_core (P := P) (hi0 := x * H / 2 ^ 64) (mid0 := x * H % 2 ^ 64)
    (mid2 := x * L / 2 ^ 64) (lo2 := x * L % 2 ^ 64) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) (by omega) (by omega) (by omega) h1 h2

/-! ## Step 2: the word value is uscaleQ -/

/-- x · pm mod 2^N stays more than one 64-bit word away from 0 and from 2^N:
2^64 < x · pm mod 2^N ≤ 2^N − 2^64. -/
def Inner (x : ℕ) (p : ℤ) (N : ℕ) : Prop :=
  2 ^ 64 < x * pmNat p % 2 ^ N ∧ x * pmNat p % 2 ^ N + 2 ^ 64 ≤ 2 ^ N

/-- Reading P = K · t + r, with 0 ≤ r < K, as a natural division by K. -/
theorem nat_div_mod_of_eq {P K : ℕ} {t : ℤ} {r : ℚ} (hK : 0 < K) (h : (P : ℚ) = K * t + r)
    (h0 : 0 ≤ r) (h1 : r < K) : ((P / K : ℕ) : ℤ) = t ∧ ((P % K : ℕ) : ℚ) = r := by
  have hrr : (((P : ℤ) - K * t : ℤ) : ℚ) = r := by push_cast; linarith
  have h0' : 0 ≤ (P : ℤ) - K * t := by exact_mod_cast hrr ▸ h0
  have h1' : (P : ℤ) - K * t < K := by exact_mod_cast hrr ▸ h1
  have hu := (Int.ediv_emod_unique (a := (P : ℤ)) (b := (K : ℤ)) (q := t)
    (r := (P : ℤ) - K * t) (by exact_mod_cast hK)).mpr ⟨by ring, h0', h1'⟩
  refine ⟨by rw [Int.natCast_div]; exact hu.1, ?_⟩
  rw [← hrr, ← hu.2]
  rfl

/-- The same with K = 2^N. -/
theorem nat_div_mod_two_pow {P N : ℕ} {t : ℤ} {r : ℚ} (h : (P : ℚ) = 2 ^ N * t + r)
    (h0 : 0 ≤ r) (h1 : r < 2 ^ N) :
    ((P / 2 ^ N : ℕ) : ℤ) = t ∧ ((P % 2 ^ N : ℕ) : ℚ) = r :=
  nat_div_mod_of_eq (K := 2 ^ N) (by positivity) (by push_cast; exact h) h0
    (by push_cast; exact h1)

/-- With N = −e − pe − 1 ≥ 64 and x < 2^64: x · pm = 2^N · topℝ + (lowℝ + ε), where
lowℝ = x · pmℝ mod 2^N ∈ [0, 2^N) and the rounding error ε = x · (pm − pmℝ) ∈ [0, 2^64). -/
theorem prod_split (x : ℕ) (e p : ℤ) (N : ℕ) (hx : x < 2 ^ 64)
    (hN : (N : ℤ) = -e - pe p - 1) (hN64 : 64 ≤ N) :
    ∃ ε : ℚ, 0 ≤ ε ∧ ε < 2 ^ 64 ∧
      ((x * pmNat p : ℕ) : ℚ) = 2 ^ N * topR x e p + (lowR x e p + ε) ∧
      0 ≤ lowR x e p ∧ lowR x e p < 2 ^ N := by
  have hb : bits x ≤ 64 := Nat.size_le.mpr hx
  have hmN : (middleBits x e p).toNat + bits x = N := by unfold middleBits; omega
  have h2N : (2 : ℚ) ^ (middleBits x e p).toNat * 2 ^ bits x = 2 ^ N := by
    rw [← pow_add, hmN]
  obtain ⟨hl0, hl1⟩ := lowR_bounds x e p
  obtain ⟨he0, he1⟩ := prod_bounds x p
  have hb64 : (2 : ℚ) ^ bits x ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) hb
  refine ⟨(x : ℚ) * pm p - x * pmR p, by linarith, by linarith, ?_, hl0, h2N ▸ hl1⟩
  rw [pmNat_eq]
  push_cast
  rw [lowR_eq, ← h2N]
  ring

/-- Exact results: x · pm / 2^N = topℝ and x · pm mod 2^N < 2^64. -/
theorem word_of_exact (x : ℕ) (e p : ℤ) (N : ℕ) (hx : x < 2 ^ 64)
    (hN : (N : ℤ) = -e - pe p - 1) (hN64 : 64 ≤ N) (hex : lowR x e p = 0) :
    ((x * pmNat p / 2 ^ N : ℕ) : ℤ) = topR x e p ∧ x * pmNat p % 2 ^ N < 2 ^ 64 := by
  obtain ⟨ε, he0, he1, hP, -, -⟩ := prod_split x e p N hx hN hN64
  rw [hex, zero_add] at hP
  have h64 : (2 : ℚ) ^ 64 ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN64
  obtain ⟨hq, hr⟩ := nat_div_mod_two_pow hP he0 (by linarith)
  refine ⟨hq, ?_⟩
  have : ((x * pmNat p % 2 ^ N : ℕ) : ℚ) < 2 ^ 64 := by rw [hr]; exact he1
  exact_mod_cast this

/-- Inexact results with x · pm mod 2^N > 2^64: the carry from ε did not reach the top, so
x · pm / 2^N = topℝ. -/
theorem word_of_inexact (x : ℕ) (e p : ℤ) (N : ℕ) (hx : x < 2 ^ 64)
    (hN : (N : ℤ) = -e - pe p - 1) (hN64 : 64 ≤ N)
    (hR : 2 ^ 64 < x * pmNat p % 2 ^ N) : ((x * pmNat p / 2 ^ N : ℕ) : ℤ) = topR x e p := by
  obtain ⟨ε, he0, he1, hP, hl0, hl1⟩ := prod_split x e p N hx hN hN64
  have hpos : (0 : ℚ) < 2 ^ N := by positivity
  have h64 : (2 : ℚ) ^ 64 ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN64
  by_cases hlt : lowR x e p + ε < 2 ^ N
  · exact (nat_div_mod_two_pow hP (by linarith) hlt).1
  · -- Otherwise x · pm = 2^N · (topℝ + 1) + (lowℝ + ε − 2^N), and the remainder is < ε.
    exfalso
    rw [not_lt] at hlt
    obtain ⟨-, hr⟩ := nat_div_mod_two_pow (t := topR x e p + 1)
      (r := lowR x e p + ε - 2 ^ N) (by push_cast; rw [hP]; ring) (by linarith)
      (by linarith)
    have : ((x * pmNat p % 2 ^ N : ℕ) : ℚ) < 2 ^ 64 := by rw [hr]; linarith
    have : x * pmNat p % 2 ^ N < 2 ^ 64 := by exact_mod_cast this
    omega

/-- **Steps 1 and 2.** If the result is exact, or x · pm mod 2^N is more than a word away
from 0 and 2^N, the word code computes uscaleQ. Here N = s + 129 and 0 ≤ s ≤ 63. -/
theorem uscale_eq_of_inner (x : ℕ) (e p lp : ℤ) (hx : x < 2 ^ 64) (hp1 : -400 ≤ p)
    (hp2 : p ≤ 400) (hlp : lp = pe p + 127) (hs0 : 0 ≤ -(e + lp + 3))
    (hs : -(e + lp + 3) ≤ 63)
    (hgood : lowR x e p ≠ 0 → Inner x p ((-(e + lp + 3)).toNat + 129)) :
    (uscale x (prescale e p lp) : ℤ) = uscaleQ x e p := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = (-(e + lp + 3)).toNat + 129 := ⟨_, rfl⟩
  rw [← hNdef] at hgood
  have hN : (N : ℤ) = -e - pe p - 1 := by omega
  have hN64 : 64 ≤ N := by omega
  have hP : x * pmNat p + x * pmLo p = x * pmHi p * 2 ^ 64 := by
    rw [← Nat.mul_add, pmNat_add_pmLo, Nat.mul_assoc]
  have hm : 0 ≤ middleBits x e p := by
    have : bits x ≤ 64 := Nat.size_le.mpr hx
    unfold middleBits
    omega
  rw [← scaleR_correct x e p hm, scaleR]
  by_cases hex : lowR x e p = 0
  · obtain ⟨hq, hr⟩ := word_of_exact x e p N hx hN hN64 hex
    have h65 : (2 : ℕ) ^ 65 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : x * pmNat p % 2 ^ ((-(e + lp + 3)).toNat + 129) ≠ 2 ^ 64 := by
      rw [← hNdef]; omega
    have h2 : x * pmNat p % 2 ^ ((-(e + lp + 3)).toNat + 129) + 2 ^ 64
        ≤ 2 ^ ((-(e + lp + 3)).toNat + 129) := by
      rw [← hNdef]; omega
    rw [prescale, uscale_word hx (pmHi_lt hp1 hp2) (pmLo_lt p) hs0 (by omega) hP h1 h2,
      ← hNdef, ite_eq_right (show ¬ 2 ^ 64 ≤ x * pmNat p % 2 ^ N by omega),
      ite_eq_right (show ¬ lowR x e p ≠ 0 from fun h => h hex)]
    push_cast at hq ⊢
    rw [hq]
  · obtain ⟨hR1, hR2⟩ := hgood hex
    have hq := word_of_inexact x e p N hx hN hN64 hR1
    have h1 : x * pmNat p % 2 ^ ((-(e + lp + 3)).toNat + 129) ≠ 2 ^ 64 := by
      rw [← hNdef]; omega
    have h2 : x * pmNat p % 2 ^ ((-(e + lp + 3)).toNat + 129) + 2 ^ 64
        ≤ 2 ^ ((-(e + lp + 3)).toNat + 129) := by
      rw [← hNdef]; omega
    rw [prescale, uscale_word hx (pmHi_lt hp1 hp2) (pmLo_lt p) hs0 (by omega) hP h1 h2,
      ← hNdef, ite_eq_left (show 2 ^ 64 ≤ x * pmNat p % 2 ^ N by omega), ite_eq_left hex]
    push_cast at hq ⊢
    rw [hq]

/-! ## Step 3: x · pm mod 2^N is more than a word away from 0 and 2^N -/

/-- From bounds on lowℝ: 2^65 ≤ lowℝ ≤ 2^N − 2^65 gives `Inner`. -/
theorem inner_of_lowR_bounds (x : ℕ) (e p : ℤ) (N : ℕ) (hx : x < 2 ^ 64)
    (hN : (N : ℤ) = -e - pe p - 1) (hN64 : 64 ≤ N) (hlo : (2 : ℚ) ^ 65 ≤ lowR x e p)
    (hhi : lowR x e p + 2 ^ 65 ≤ 2 ^ N) : Inner x p N := by
  obtain ⟨ε, he0, he1, hP, hl0, hl1⟩ := prod_split x e p N hx hN hN64
  have h65 : (2 : ℚ) ^ 65 = 2 * 2 ^ 64 := by norm_num
  obtain ⟨-, hr⟩ := nat_div_mod_two_pow hP (by linarith) (by linarith)
  have h1 : (2 : ℚ) ^ 64 < ((x * pmNat p % 2 ^ N : ℕ) : ℚ) := by rw [hr]; linarith
  have h2 : ((x * pmNat p % 2 ^ N : ℕ) : ℚ) + 2 ^ 64 ≤ ((2 ^ N : ℕ) : ℚ) := by
    rw [hr]; push_cast; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Small positive powers, p ∈ [0, 27], inexact: 2^65 ≤ lowℝ ≤ 2^N − 2^65. Here
x · pmℝ = x · 5^p · 2^k with k ≥ 65 is an integer divisible by 2^65 (Cox's Lemma 7). -/
theorem lowR_bounds_small_pos (x : ℕ) (e p : ℤ) (hp0 : 0 ≤ p) (hp : p ≤ 27)
    (hN : 65 ≤ (middleBits x e p).toNat + bits x) (hinex : lowR x e p ≠ 0) :
    (2 : ℚ) ^ 65 ≤ lowR x e p ∧
      lowR x e p + 2 ^ 65 ≤ 2 ^ ((middleBits x e p).toNat + bits x) := by
  have hk := shift_ge_of_le p hp
  obtain ⟨k, hk'⟩ : ∃ k : ℕ, p - pe p = k := ⟨(p - pe p).toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, by omega⟩
  have hn : ((1 : ℕ) : ℚ) * ((x : ℚ) * pmR q) = (((x : ℤ) * 5 ^ q * 2 ^ k : ℤ) : ℚ) := by
    rw [pmR_eq_five, hk', zpow_natCast, zpow_natCast]
    push_cast
    ring
  set t := min k ((middleBits x e (q : ℤ)).toNat + bits x)
  have ht : (2 : ℤ) ^ t ∣ (x : ℤ) * 5 ^ q * 2 ^ k :=
    (pow_dvd_pow 2 (min_le_left _ _)).mul_left _
  obtain ⟨hlo, hhi⟩ := lowR_spacing x e q 1 _ t one_pos hn ht (min_le_right _ _) hinex
  push_cast at hlo hhi
  rw [one_mul] at hlo hhi
  have h65 : (2 : ℚ) ^ 65 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add]
  constructor <;> linarith

/-- Small negative powers, p ∈ [−27, −1], inexact: 2^65 ≤ lowℝ ≤ 2^N − 2^65 once
N ≥ 128. Here 5^−p · x · pmℝ = x · 2^k with k ≥ 130, and 5^−p < 2^63 (Cox's Lemma 8). -/
theorem lowR_bounds_small_neg (x : ℕ) (e p : ℤ) (hp0 : -27 ≤ p) (hp : p < 0)
    (hN : 128 ≤ (middleBits x e p).toNat + bits x) (hinex : lowR x e p ≠ 0) :
    (2 : ℚ) ^ 65 ≤ lowR x e p ∧
      lowR x e p + 2 ^ 65 ≤ 2 ^ ((middleBits x e p).toNat + bits x) := by
  have hk := shift_ge_of_neg p hp
  obtain ⟨k, hk'⟩ : ∃ k : ℕ, p - pe p = k := ⟨(p - pe p).toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = -(q : ℤ) := ⟨(-p).toNat, by omega⟩
  have hq : q ≤ 27 := by omega
  have hn : ((5 ^ q : ℕ) : ℚ) * ((x : ℚ) * pmR (-(q : ℤ))) = (((x : ℤ) * 2 ^ k : ℤ) : ℚ) := by
    rw [pmR_eq_five, hk', zpow_natCast, zpow_neg, zpow_natCast]
    push_cast
    field_simp
  set t := min k ((middleBits x e (-(q : ℤ))).toNat + bits x)
  have ht : (2 : ℤ) ^ t ∣ (x : ℤ) * 2 ^ k := (pow_dvd_pow 2 (min_le_left _ _)).mul_left _
  obtain ⟨hlo, hhi⟩ :=
    lowR_spacing x e _ (5 ^ q) _ t (by positivity) hn ht (min_le_right _ _) hinex
  push_cast at hlo hhi
  -- 5^q · 2^65 < 2^128 ≤ 2^t.
  have h5 : (5 : ℚ) ^ q < 2 ^ 63 :=
    calc (5 : ℚ) ^ q ≤ 5 ^ 27 := pow_le_pow_right₀ (by norm_num) hq
      _ < 2 ^ 63 := by norm_num
  have key : (5 : ℚ) ^ q * 2 ^ 65 ≤ 2 ^ t :=
    calc (5 : ℚ) ^ q * 2 ^ 65 ≤ 2 ^ 63 * 2 ^ 65 := by gcongr
      _ = 2 ^ 128 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
  have h5pos : (0 : ℚ) < 5 ^ q := by positivity
  rw [pow_add]
  constructor
  · exact le_of_mul_le_mul_left (key.trans hlo) h5pos
  · have := le_of_mul_le_mul_left (key.trans hhi) h5pos
    linarith

/-- Large powers, 28 ≤ |p| ≤ 400: the kernel check of FastTable.lean, for
x = 2^9 · x′ with x′ ∈ [2^53, 2^55) and N ≥ 130. -/
theorem inner_large {x : ℕ} {p : ℤ} {N : ℕ} (hx1 : 2 ^ 62 ≤ x) (hx2 : x < 2 ^ 64)
    (hx9 : 2 ^ 9 ∣ x) (hp1 : 28 ≤ |p|) (hp2 : |p| ≤ 400) (hN : 130 ≤ N) : Inner x p N := by
  obtain ⟨x', rfl⟩ := hx9
  have hx1' : 2 ^ 53 ≤ x' := by omega
  have hx2' : x' < 2 ^ 55 := by omega
  obtain ⟨hc1, hc2⟩ := checkFast_spec (checkFast_of_large hp1 hp2) hx1' hx2'
  set c := pmNat p
  -- x · c mod 2^N = 2^9 · (c · x′ mod 2^(N−9)).
  have hpowN : (2 : ℕ) ^ N = 2 ^ 9 * 2 ^ (N - 9) := by
    rw [← pow_add, show 9 + (N - 9) = N by omega]
  have hmod : 2 ^ 9 * x' * c % 2 ^ N = 2 ^ 9 * (c * x' % 2 ^ (N - 9)) := by
    rw [hpowN, Nat.mul_assoc, Nat.mul_comm x' c, Nat.mul_mod_mul_left]
  -- Y = c · x′ mod 2^(N−9) has Y mod 2^121 = c · x′ mod 2^121.
  have hpow9 : (2 : ℕ) ^ (N - 9) = 2 ^ 121 * 2 ^ (N - 130) := by
    rw [← pow_add, show 121 + (N - 130) = N - 9 by omega]
  have hY : c * x' % 2 ^ (N - 9) % 2 ^ 121 = c * x' % 2 ^ 121 :=
    Nat.mod_mod_of_dvd _ ⟨2 ^ (N - 130), hpow9⟩
  have hYlt : c * x' % 2 ^ (N - 9) < 2 ^ 121 * 2 ^ (N - 130) := by
    rw [← hpow9]; exact Nat.mod_lt _ (by positivity)
  have hYsplit := Nat.div_add_mod (c * x' % 2 ^ (N - 9)) (2 ^ 121)
  rw [hY] at hYsplit
  generalize c * x' % 2 ^ (N - 9) = Y at hYsplit hYlt hmod
  generalize 2 ^ (N - 130) = K at hYlt hpow9
  have hq : Y / 2 ^ 121 < K := by
    by_contra h
    rw [not_lt] at h
    have : 2 ^ 121 * K ≤ 2 ^ 121 * (Y / 2 ^ 121) := Nat.mul_le_mul_left _ h
    omega
  have hq' : 2 ^ 121 * (Y / 2 ^ 121) + 2 ^ 121 ≤ 2 ^ 121 * K := by
    have := Nat.mul_le_mul_left (2 ^ 121) (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at this
    exact this
  unfold Inner
  rw [hmod, hpowN, hpow9]
  constructor <;> omega

/-! ## The main theorem -/

/-- **The fast uscale is exact.** For 2^62 ≤ x < 2^64 with 2^9 ∣ x, |p| ≤ 400,
lp = ⌊log₂ 10^p⌋ = pe p + 127 and 1 ≤ s = −(e + lp + 3) ≤ 63, Cox's optimized uscale
returns the exact unrounded value ⟨x · 2^e · 10^p⟩, read as an integer. -/
theorem uscale_correct (x : ℕ) (e p lp : ℤ) (hx1 : 2 ^ 62 ≤ x) (hx2 : x < 2 ^ 64)
    (hx9 : 2 ^ 9 ∣ x) (hp : |p| ≤ 400) (hlp : lp = pe p + 127) (hs1 : 1 ≤ -(e + lp + 3))
    (hs2 : -(e + lp + 3) ≤ 63) : (uscale x (prescale e p lp) : ℤ) = uscaleQ x e p := by
  rw [abs_le] at hp
  refine uscale_eq_of_inner x e p lp hx2 hp.1 hp.2 hlp (by omega) hs2 (fun hinex => ?_)
  set N := (-(e + lp + 3)).toNat + 129
  have hN : (N : ℤ) = -e - pe p - 1 := by omega
  have hb : bits x ≤ 64 := Nat.size_le.mpr hx2
  have hmN : (middleBits x e p).toNat + bits x = N := by unfold middleBits; omega
  by_cases hsmall : -27 ≤ p ∧ p ≤ 27
  · obtain ⟨hlo, hhi⟩ : (2 : ℚ) ^ 65 ≤ lowR x e p ∧
        lowR x e p + 2 ^ 65 ≤ 2 ^ ((middleBits x e p).toNat + bits x) := by
      rcases le_or_gt 0 p with h0 | h0
      · exact lowR_bounds_small_pos x e p h0 hsmall.2 (by omega) hinex
      · exact lowR_bounds_small_neg x e p hsmall.1 h0 (by omega) hinex
    rw [hmN] at hhi
    exact inner_of_lowR_bounds x e p N hx2 hN (by omega) hlo hhi
  · exact inner_large hx1 hx2 hx9 (by rw [le_abs]; omega) (by rw [abs_le]; omega) (by omega)

/-- For |p| ≤ 27 the shape of x does not matter: any x < 2^64 and 0 ≤ s ≤ 63 will do. -/
theorem uscale_correct_small (x : ℕ) (e p lp : ℤ) (hx : x < 2 ^ 64) (hp : |p| ≤ 27)
    (hlp : lp = pe p + 127) (hs0 : 0 ≤ -(e + lp + 3)) (hs : -(e + lp + 3) ≤ 63) :
    (uscale x (prescale e p lp) : ℤ) = uscaleQ x e p := by
  rw [abs_le] at hp
  refine uscale_eq_of_inner x e p lp hx (by omega) (by omega) hlp hs0 hs (fun hinex => ?_)
  set N := (-(e + lp + 3)).toNat + 129
  have hN : (N : ℤ) = -e - pe p - 1 := by omega
  have hb : bits x ≤ 64 := Nat.size_le.mpr hx
  have hmN : (middleBits x e p).toNat + bits x = N := by unfold middleBits; omega
  obtain ⟨hlo, hhi⟩ : (2 : ℚ) ^ 65 ≤ lowR x e p ∧
      lowR x e p + 2 ^ 65 ≤ 2 ^ ((middleBits x e p).toNat + bits x) := by
    rcases le_or_gt 0 p with h0 | h0
    · exact lowR_bounds_small_pos x e p h0 hp.2 (by omega) hinex
    · exact lowR_bounds_small_neg x e p hp.1 h0 (by omega) hinex
  rw [hmN] at hhi
  exact inner_of_lowR_bounds x e p N hx hN (by omega) hlo hhi

/-! ## The inputs Short and FixedWidth pass

unpack64 returns m with 2^63 ≤ m < 2^64 and 2^z ∣ m, where z = 11 for normals and
z = 64 − bits(mant) ≥ 12 for subnormals. FixedWidth passes m. Short passes m,
max = m + 2^(z−1), and min = m − 2^(z−1), or min = 2^63 − 2^9 for a skewed power of two.
All of them satisfy `uscale_correct`'s hypotheses on x. -/

/-- m itself: 2^9 ∣ m once 2^z ∣ m with z ≥ 9. -/
theorem fast_input_mant {m z : ℕ} (h1 : 2 ^ 63 ≤ m) (h2 : m < 2 ^ 64) (hz : 9 ≤ z)
    (hd : 2 ^ z ∣ m) : 2 ^ 62 ≤ m ∧ m < 2 ^ 64 ∧ 2 ^ 9 ∣ m :=
  ⟨by omega, h2, (pow_dvd_pow 2 hz).trans hd⟩

/-- Short's min = m − 2^(z−1): still at least 2^62, since 2^(z−1) ≤ m / 2. -/
theorem fast_input_sub_half {m z : ℕ} (h1 : 2 ^ 63 ≤ m) (h2 : m < 2 ^ 64) (hz : 10 ≤ z)
    (hd : 2 ^ z ∣ m) : 2 ^ 62 ≤ m - 2 ^ (z - 1) ∧ m - 2 ^ (z - 1) < 2 ^ 64 ∧
      2 ^ 9 ∣ m - 2 ^ (z - 1) := by
  have hle : 2 ^ z ≤ m := Nat.le_of_dvd (by omega) hd
  have hz2 : 2 ^ z = 2 * 2 ^ (z - 1) := by rw [← pow_succ']; congr 1; omega
  have h9 : 2 ^ 9 ∣ 2 ^ (z - 1) := pow_dvd_pow 2 (by omega)
  exact ⟨by omega, by omega, Nat.dvd_sub ((pow_dvd_pow 2 (by omega)).trans hd) h9⟩

/-- Short's max = m + 2^(z−1): still below 2^64, since m ≤ 2^64 − 2^z. -/
theorem fast_input_add_half {m z : ℕ} (h1 : 2 ^ 63 ≤ m) (h2 : m < 2 ^ 64) (hz : 10 ≤ z)
    (hd : 2 ^ z ∣ m) : 2 ^ 62 ≤ m + 2 ^ (z - 1) ∧ m + 2 ^ (z - 1) < 2 ^ 64 ∧
      2 ^ 9 ∣ m + 2 ^ (z - 1) := by
  have hle : 2 ^ z ≤ m := Nat.le_of_dvd (by omega) hd
  have hz64 : z < 64 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by omega)
  have hz2 : 2 ^ z = 2 * 2 ^ (z - 1) := by rw [← pow_succ']; congr 1; omega
  have h9 : 2 ^ 9 ∣ 2 ^ (z - 1) := pow_dvd_pow 2 (by omega)
  -- m = 2^z · k with k < 2^(64−z), so m + 2^z ≤ 2^64.
  have hm : m + 2 ^ z ≤ 2 ^ 64 := by
    obtain ⟨k, rfl⟩ := hd
    have h64 : (2 : ℕ) ^ 64 = 2 ^ z * 2 ^ (64 - z) := by
      rw [← pow_add, show z + (64 - z) = 64 by omega]
    rw [h64] at h2 ⊢
    have hk : k < 2 ^ (64 - z) := Nat.lt_of_mul_lt_mul_left h2
    calc 2 ^ z * k + 2 ^ z = 2 ^ z * (k + 1) := by ring
      _ ≤ 2 ^ z * 2 ^ (64 - z) := Nat.mul_le_mul_left _ hk
  exact ⟨by omega, by omega, Nat.dvd_add ((pow_dvd_pow 2 (by omega)).trans hd) h9⟩

/-- Short's min for a skewed power of two, m = 2^63 and z = 11: 2^63 − 2^9, a 63-bit x. -/
theorem fast_input_skewed :
    2 ^ 62 ≤ 2 ^ 63 - 2 ^ 9 ∧ 2 ^ 63 - 2 ^ 9 < 2 ^ 64 ∧ 2 ^ 9 ∣ 2 ^ 63 - 2 ^ 9 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

end Uscale
