/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Lemma_7_7_2_PowLift
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Lemma 7.7.2: lifting the congruence `a ≡ 1 + p ^ e` to the `p`-th power

Shoup, Lemma 7.31 (§7.5 The structure of `ZMod nˣ`). Let `p` be a prime and `e` a positive
integer with `p ^ e > 2`. If `a ≡ 1 + p ^ e (mod p ^ (e + 1))`, then
`a ^ p ≡ 1 + p ^ (e + 1) (mod p ^ (e + 2))`.

The reusable statement, together with its integer-divisibility and `ZMod` residue-class
formulations, lives in `Ch7.Lemma_7_7_2_PowLift`.
-/

public section

/-- Lemma 7.7.2. Let `p` be a prime and `e` a positive integer with `p ^ e > 2`. If
`a ≡ 1 + p ^ e [MOD p ^ (e + 1)]`, then `a ^ p ≡ 1 + p ^ (e + 1) [MOD p ^ (e + 2)]`. -/
theorem pow_modEq_one_add_pow (p e a : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hpe : 2 < p ^ e)
    (h : a ≡ 1 + p ^ e [MOD p ^ (e + 1)]) :
    a ^ p ≡ 1 + p ^ (e + 1) [MOD p ^ (e + 2)] :=
  PowCongruence.pow_modEq_one_add_pow p e a hp he hpe h


theorem pow_int_modEq_one_add_pow (p e : ℕ) (a : ℤ) (hp : p.Prime)
    (he : 1 ≤ e) (hpe : 2 < p ^ e)
    (h : a ≡ 1 + (p : ℤ) ^ e [ZMOD (p : ℤ) ^ (e + 1)]) :
    a ^ p ≡ 1 + (p : ℤ) ^ (e + 1) [ZMOD (p : ℤ) ^ (e + 2)] := by
      have hmul : e + 2 ≤ e * p := by
        by_cases he1 : e = 1
        · subst e
          simp only [pow_one] at hpe
          omega
        · have hh := Nat.mul_le_mul_left e hp.two_le
          omega
      have hpe1 : e + 2 ≤ (e + 1) * p := by
        exact hmul.trans (Nat.mul_le_mul_right p (by omega))
      have hpre (z : ℤ) (hz : z ≡ 1 + (p : ℤ) ^ e [ZMOD (p : ℤ) ^ (e + 1)]) :
          z ^ p ≡ (1 + (p : ℤ) ^ e) ^ p [ZMOD (p : ℤ) ^ (e + 2)] := by
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hz
        let u : ℤ := (p : ℤ) ^ (e + 1) * k
        have hz' : 1 + (p : ℤ) ^ e = u + z := by
          change 1 + (p : ℤ) ^ e - z = u at hk
          omega
        have hum : (p : ℤ) ^ (e + 2) ∣ u ^ p := by
          dsimp [u]
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ hpe1) _
        have hul : (p : ℤ) ^ (e + 2) ∣ (p : ℤ) * u := by
          dsimp [u]
          rw [pow_succ' (p : ℤ) (e + 1), ← mul_assoc]
          exact dvd_mul_right _ _
        exact Int.modEq_iff_dvd.mpr (hz' ▸ hp.dvd_add_pow_sub_pow_of_dvd (x := u) (y := z) hum hul)
      have hpost : (1 + (p : ℤ) ^ e) ^ p ≡ 1 + (p : ℤ) ^ (e + 1) [ZMOD (p : ℤ) ^ (e + 2)] := by
        have hdiv : (p : ℤ) ∣ (p : ℤ) ^ e := by
          simpa only [pow_one] using (pow_dvd_pow (p : ℤ) he)
        have hdiv' : (p : ℤ) * (p : ℤ) ^ e * (p : ℤ) ∣ ((p : ℤ) ^ e) ^ p := by
          rw [← pow_mul, ← pow_succ' (p : ℤ) e, ← pow_succ (p : ℤ) (e + 1)]
          exact pow_dvd_pow _ hmul
        obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_eq hp hdiv hdiv' (1 : ℤ)
        rw [mul_one] at hy
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-y, ?_⟩
        rw [hy, pow_succ' (p : ℤ) (e + 1), pow_succ' (p : ℤ) e]
        ring
      exact (hpre a h).trans hpost

end
