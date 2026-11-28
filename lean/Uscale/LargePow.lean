/-
Cox's Lemmas 9 and 10: large powers, 28 ≤ |p| ≤ 400 (docs/PROOF.md#large-powers).

Source: Russ Cox, "Fast Unrounded Scaling: Proof by Ivy", 19 January 2026,
<https://research.swtch.com/fp-proof>, sections "Large Powers", "Modular Proof",
"Large Powers, Printing" and "Large Powers, Parsing".

For each table entry c = pm p, the check is that every b-bit x has
x · c mod 2^(b+m) ≥ 2^(b+1), which means middle ≥ 2. Lemma 4 then gives correctness. Cox's two
reductions make one check per entry enough:
* **Narrower inputs.** x and x · 2^k have the same middle, so checking x ∈ [2^(b−1), 2^b)
  covers every x with bits x ≤ b.
* **Wider middles.** middle mod 2^m only grows with m, so checking m covers every m' ≥ m.

`checkGe` decides "c · x mod M ≥ L for all x ∈ [xmin, xmax]" with one call to `modfirst`, as
Cox's modfind does. The kernel runs it on all 746 entries (`checkAll_print`,
`checkAll_parse`) through `decide +kernel`, with no `native_decide`.
-/
import Uscale.Carry
import Uscale.ModFirst
import Uscale.Table
import Uscale.SmallPow

namespace Uscale

/-! ### Checking a whole range of x with one modfirst -/

/-- `checkGe fuel c M L xmin xmax = true` means c · x mod M ≥ L for every x ∈ [xmin, xmax].
It starts at xmin with residue xr ≥ L, and asks modfirst for the least step d that wraps
the residue into [0, L). -/
def checkGe (fuel c M L xmin xmax : ℕ) : Bool :=
  if M = 0 then false
  else if c * xmin % M < L then false
  else if L = 0 then true
  else
    match modfirst fuel c M (M - c * xmin % M) (M - c * xmin % M + L - 1) with
    | some none => true
    | some (some d) => decide (xmax < xmin + d)
    | none => false

theorem checkGe_correct {fuel c M L xmin xmax : ℕ} (h : checkGe fuel c M L xmin xmax = true)
    {x : ℕ} (hx1 : xmin ≤ x) (hx2 : x ≤ xmax) : L ≤ c * x % M := by
  unfold checkGe at h
  split_ifs at h with hM hxr hL
  · omega
  by_contra hlt
  rw [not_le] at hlt
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  obtain ⟨d', rfl⟩ : ∃ d', x = xmin + d' := ⟨x - xmin, by omega⟩
  have hsplit : c * (xmin + d') % M = (c * xmin % M + c * d' % M) % M := by
    rw [Nat.mul_add, Nat.add_mod]
  have hA : c * xmin % M < M := Nat.mod_lt _ hMpos
  have hB : c * d' % M < M := Nat.mod_lt _ hMpos
  -- The residue starts at xr ≥ L, so dropping below L means it wrapped past M.
  have hwrap : M ≤ c * xmin % M + c * d' % M := by
    by_contra hw
    rw [not_le] at hw
    rw [hsplit, Nat.mod_eq_of_lt hw] at hlt
    omega
  have hval : c * (xmin + d') % M = c * xmin % M + c * d' % M - M := by
    rw [hsplit, Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt (by omega)]
  have hhit : Hit c M (M - c * xmin % M) (M - c * xmin % M + L - 1) d' := by
    unfold Hit
    omega
  split at h
  · rename_i hmf
    exact (modfirst_correct _ _ _ _ _ _ hmf) d' hhit
  · rename_i d hmf
    have hd := (modfirst_correct _ _ _ _ _ _ hmf).2 d' hhit
    simp only [decide_eq_true_eq] at h
    omega
  · simp at h

/-! ### One table entry -/

/-- The check for one table entry c: every x ∈ [2^(b−1), 2^b) has
c · x mod 2^(b+m) ≥ 2^(b+1). -/
def checkEntry (b m c : ℕ) : Bool :=
  checkGe 300 c (2 ^ (b + m)) (2 ^ (b + 1)) (2 ^ (b - 1)) (2 ^ b - 1)

theorem bits_bounds {x : ℕ} (hx : 0 < x) : 2 ^ (bits x - 1) ≤ x ∧ x < 2 ^ bits x := by
  refine ⟨?_, Nat.lt_size_self x⟩
  by_contra h
  rw [not_le, ← Nat.size_le] at h
  have := Nat.size_pos.mpr hx
  unfold bits at h
  omega

/-- The two reductions: a passing check for pm p gives middle ≥ 2 for every x with
1 ≤ bits x ≤ b and every middle width m' ≥ m. -/
theorem middle_ge_two_of_check {b0 m0 : ℕ} {p : ℤ} (hb0 : 1 ≤ b0)
    (hcheck : checkEntry b0 m0 (pm p) = true) {x : ℕ} {e : ℤ} (hx : 0 < x)
    (hb : bits x ≤ b0) (hm : (m0 : ℤ) ≤ middleBits x e p) : 2 ≤ middle x e p := by
  obtain ⟨hx1, hx2⟩ := bits_bounds hx
  have hb1 : 1 ≤ bits x := Nat.size_pos.mpr hx
  -- x̃ = x · 2^(b0 − b) is a b0-bit input.
  have hxt1 : 2 ^ (b0 - 1) ≤ x * 2 ^ (b0 - bits x) := by
    calc 2 ^ (b0 - 1) = 2 ^ (bits x - 1) * 2 ^ (b0 - bits x) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ x * 2 ^ (b0 - bits x) := Nat.mul_le_mul_right _ hx1
  have hxt2 : x * 2 ^ (b0 - bits x) ≤ 2 ^ b0 - 1 := by
    have h := Nat.mul_lt_mul_of_pos_right hx2 (Nat.two_pow_pos (b0 - bits x))
    rw [← pow_add, show bits x + (b0 - bits x) = b0 by omega] at h
    omega
  have hc := checkGe_correct hcheck hxt1 hxt2
  -- pm · x̃ mod 2^(b0+m0) = (x · pm mod 2^(b+m0)) · 2^(b0−b).
  have hmod : pm p * (x * 2 ^ (b0 - bits x)) % 2 ^ (b0 + m0)
      = x * pm p % 2 ^ (bits x + m0) * 2 ^ (b0 - bits x) := by
    rw [show b0 + m0 = (bits x + m0) + (b0 - bits x) by omega, pow_add, ← Nat.mul_assoc,
      Nat.mul_comm (pm p) x, Nat.mul_mod_mul_right]
  rw [hmod, show b0 + 1 = (bits x + 1) + (b0 - bits x) by omega, pow_add] at hc
  have h2 : 2 ^ (bits x + 1) ≤ x * pm p % 2 ^ (bits x + m0) :=
    Nat.le_of_mul_le_mul_right hc (Nat.two_pow_pos _)
  -- So the m0-bit middle is at least 2.
  have hmid0 : 2 ≤ x * pm p / 2 ^ bits x % 2 ^ m0 := by
    rw [← Nat.mod_mul_right_div_self, ← pow_add, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    rw [pow_succ] at h2
    omega
  -- A middle with M ≥ m0 bits is at least the m0-bit one.
  have hM : m0 ≤ (middleBits x e p).toNat := by omega
  rw [middle]
  calc 2 ≤ x * pm p / 2 ^ bits x % 2 ^ m0 := hmid0
    _ = x * pm p / 2 ^ bits x % 2 ^ (middleBits x e p).toNat % 2 ^ m0 :=
        (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hM)).symm
    _ ≤ _ := Nat.mod_le _ _

/-- A passing check for pm p makes Scale correct, with middle ≠ 1, for every x with
bits x ≤ b and every middle width of at least m. -/
theorem scale_of_check {b0 m0 : ℕ} {p : ℤ} (hb0 : 1 ≤ b0)
    (hcheck : checkEntry b0 m0 (pm p) = true) (x : ℕ) (e : ℤ) (hb : bits x ≤ b0)
    (hm : (m0 : ℤ) ≤ middleBits x e p) :
    scale x e p = uscaleQ x e p ∧ middle x e p ≠ 1 := by
  have hm0 : 0 ≤ middleBits x e p := by omega
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hex : lowR 0 e p = 0 := by simp [lowR, middleR, bottomR]
    obtain ⟨hs, h0⟩ := scale_exact 0 e p hm0 hex
    exact ⟨hs, by omega⟩
  · have h2 := middle_ge_two_of_check hb0 hcheck hx hb hm
    by_cases hex : lowR x e p = 0
    · exact ⟨(scale_exact x e p hm0 hex).1, by omega⟩
    · exact ⟨scale_of_middle_ne_zero x e p hm0 hex (by omega), by omega⟩

/-! ### All large powers, checked by the kernel -/

/-- `checkRange b m lo k = true`: the entries for p = lo, …, lo + k − 1 all pass. -/
def checkRange (b m : ℕ) (lo : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkEntry b m (pmNat (lo + k)) && checkRange b m lo k

theorem checkRange_spec {b m : ℕ} {lo : ℤ} {k : ℕ} (h : checkRange b m lo k = true) {i : ℕ}
    (hi : i < k) : checkEntry b m (pmNat (lo + i)) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.2 hlt
    · rw [heq]; exact h.1

/-- Every large power, p ∈ [−400, −28] ∪ [28, 400] (746 entries), passes the check. -/
def checkAll (b m : ℕ) : Bool := checkRange b m (-400) 373 && checkRange b m 28 373

/-- The printing check, b = 55 and m = 66, evaluated by the kernel. -/
theorem checkAll_print : checkAll 55 66 = true := by decide +kernel

/-- The parsing check, b = 64 and m = 73, evaluated by the kernel. -/
theorem checkAll_parse : checkAll 64 73 = true := by decide +kernel

theorem checkEntry_of_checkAll {b m : ℕ} (h : checkAll b m = true) {p : ℤ} (h1 : 28 ≤ |p|)
    (h2 : |p| ≤ 400) : checkEntry b m (pm p) = true := by
  rw [← pmNat_eq]
  simp only [checkAll, Bool.and_eq_true] at h
  rcases abs_cases p with ⟨hp, _⟩ | ⟨hp, _⟩
  · have := checkRange_spec h.2 (i := (p - 28).toNat) (by omega)
    rwa [show (28 : ℤ) + ((p - 28).toNat : ℕ) = p by omega] at this
  · have := checkRange_spec h.1 (i := (p + 400).toNat) (by omega)
    rwa [show (-400 : ℤ) + ((p + 400).toNat : ℕ) = p by omega] at this

/-- **Lemma 9** (Cox). For 28 ≤ |p| ≤ 400, b ≤ 55 and m ≥ 66, Scale computes uscale and
middle ≠ 1. -/
theorem large_pow_print (x : ℕ) (e p : ℤ) (hp1 : 28 ≤ |p|) (hp2 : |p| ≤ 400)
    (hb : bits x ≤ 55) (hm : 66 ≤ middleBits x e p) :
    scale x e p = uscaleQ x e p ∧ middle x e p ≠ 1 :=
  scale_of_check (by norm_num) (checkEntry_of_checkAll checkAll_print hp1 hp2) x e hb
    (by exact_mod_cast hm)

/-- **Lemma 10** (Cox). For 28 ≤ |p| ≤ 400, b ≤ 64 and m ≥ 73, Scale computes uscale and
middle ≠ 1. -/
theorem large_pow_parse (x : ℕ) (e p : ℤ) (hp1 : 28 ≤ |p|) (hp2 : |p| ≤ 400)
    (hb : bits x ≤ 64) (hm : 73 ≤ middleBits x e p) :
    scale x e p = uscaleQ x e p ∧ middle x e p ≠ 1 :=
  scale_of_check (by norm_num) (checkEntry_of_checkAll checkAll_parse hp1 hp2) x e hb
    (by exact_mod_cast hm)

/-! ### Cox's Theorem 1 -/

/-- **Theorem 1** (Cox), printing. For |p| ≤ 400, b ≤ 55 and m ≥ 66, Scale computes uscale
and middle ≠ 1. -/
theorem scale_correct_print (x : ℕ) (e p : ℤ) (hp : |p| ≤ 400) (hb : bits x ≤ 55)
    (hm : 66 ≤ middleBits x e p) : scale x e p = uscaleQ x e p ∧ middle x e p ≠ 1 := by
  by_cases hsmall : |p| ≤ 27
  · rw [abs_le] at hsmall
    exact scale_small x e p (by omega) hsmall.1 hsmall.2 (by omega)
  · exact large_pow_print x e p (by rw [not_le] at hsmall; exact hsmall) hp hb hm

/-- **Theorem 1** (Cox), parsing. For |p| ≤ 400, b ≤ 64 and m ≥ 73, Scale computes uscale
and middle ≠ 1. -/
theorem scale_correct_parse (x : ℕ) (e p : ℤ) (hp : |p| ≤ 400) (hb : bits x ≤ 64)
    (hm : 73 ≤ middleBits x e p) : scale x e p = uscaleQ x e p ∧ middle x e p ≠ 1 := by
  by_cases hsmall : |p| ≤ 27
  · rw [abs_le] at hsmall
    exact scale_small x e p (by omega) hsmall.1 hsmall.2 hb
  · exact large_pow_parse x e p (by rw [not_le] at hsmall; exact hsmall) hp hb hm

end Uscale
