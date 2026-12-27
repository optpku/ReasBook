/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_8_Bound

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NFComplex
open NumberField IntermediateField
set_option maxHeartbeats 1400000 in
lemma signs_aux (r : ℕ) (a : ℤ) (h : (2 : ℤ) ^ (r + 2) ∣ a ^ 2 - 1) :
    (2:ℤ)^(r+1) ∣ a-1 ∨ (2:ℤ)^(r+1) ∣ a+1 := by
  have ho : ¬(2:ℤ) ∣ a := by
    intro he
    have h1 : (2:ℤ) ∣ a^2-1 := (dvd_pow_self _ (by omega : r+2 ≠ 0)).trans h
    have h2 : (2:ℤ) ∣ a^2 := dvd_pow he (by decide : 2 ≠ 0)
    omega
  have cancel (b c : ℤ) (hb : b % 4 = 2) (hc : a^2-1 = b*c) : (2:ℤ)^(r+1) ∣ c := by
    have he : b = 2 * (b/2) := by omega
    rw [hc, he, mul_assoc, pow_succ'] at h
    exact Int.prime_two.pow_dvd_of_dvd_mul_left _ (by omega : ¬(2:ℤ) ∣ b/2)
      ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h)
  rcases (show (a+1)%4 = 2 ∨ (a-1)%4 = 2 by omega) with h1|h1
  · exact Or.inl (cancel (a+1) _ h1 (by ring))
  · exact Or.inr (cancel (a-1) _ h1 (by ring))

set_option maxHeartbeats 1400000 in
lemma signs (L : Type*) [Field L] [NumberField L] (r : ℕ) (z : L)
    (hz : IsPrimitiveRoot z (2 ^ (r + 2))) (σ : Gal(L/ℚ)) (hs : σ (σ z) = z) :
    σ z = z ∨ σ z = -z ∨ σ z = z⁻¹ ∨ σ z = -z⁻¹ := by
  have hz0 := hz.ne_zero (by positivity)
  obtain ⟨n,_,hn⟩ := hz.eq_pow_of_pow_eq_one (show (σ z)^(2^(r+2)) = 1 by
    rw [← map_pow,hz.pow_eq_one,map_one])
  have he : z^(n^2) = z := by
    rw [pow_two,pow_mul,hn,← map_pow,hn,hs]
  have hd : (2:ℤ)^(r+2) ∣ (n:ℤ)^2-1 := by
    have h := (hz.zpow_eq_one_iff_dvd ((n:ℤ)^2-1)).mp (by
      rw [zpow_sub₀ hz0, zpow_one, ← Nat.cast_pow, zpow_natCast, he, div_self hz0])
    simpa using h
  have step (k : ℤ) (hk : (2:ℤ)^(r+1) ∣ k) : (z^k)^2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    apply (hz.zpow_eq_one_iff_dvd _).mpr
    push_cast
    rw [pow_succ]
    exact mul_dvd_mul_right hk _
  rw [← hn]
  rcases signs_aux r n hd with hh|hh
  · have h := step _ hh
    rw [zpow_sub₀ hz0,zpow_natCast,zpow_one,div_pow,div_eq_one_iff_eq (pow_ne_zero 2 hz0)] at h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).imp_right Or.inl
  · have h := step _ hh
    rw [zpow_add₀ hz0,zpow_natCast,zpow_one,mul_pow] at h
    have heq : (z^n)^2 = (z⁻¹)^2 := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h
    exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp heq))

open scoped ComplexConjugate
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
lemma z_ne (L : Type*) [Field L] (r : ℕ) (z : L) (hz : IsPrimitiveRoot z (2 ^ (r + 2))) :
    z ≠ z⁻¹ := by
  intro e
  have h2 : z^2 = 1 := by
    rw [pow_two]; exact (congrArg (z * ·) e).trans (mul_inv_cancel₀ (hz.ne_zero (by positivity)))
  have h := Nat.le_of_dvd (by decide : 0 < 2) ((hz.pow_eq_one_iff_dvd _).mp h2)
  exact (not_le.mpr (show 2 < 2^(r+2) by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < r+2 by omega))) h

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
lemma sine_complex (L : Type*) [Field L] [NumberField L] (r : ℕ) (z : L)
    (hz : IsPrimitiveRoot z (2 ^ (r + 2))) :
    IsTotallyComplex (IntermediateField.adjoin ℚ ({z-z⁻¹} : Set L)) := by
  let F := IntermediateField.adjoin ℚ ({z-z⁻¹} : Set L)
  constructor
  intro v
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro he
  let f : F →+* ℂ := v.embedding
  letI : Algebra F ℂ := f.toAlgebra
  let g : L →ₐ[F] ℂ := IsAlgClosed.lift
  let y : F := ⟨z-z⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hy : g (z-z⁻¹) = f y := g.commutes y
  have ht : conj (g (z-z⁻¹)) = g (z-z⁻¹) := by
    rw [hy]
    exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
      (InfinitePlace.isReal_iff.mp he)) y
  have hu : (g z)⁻¹ = conj (g z) := Complex.inv_eq_conj
    (Complex.norm_eq_one_of_pow_eq_one
      (show (g z)^(2^(r+2)) = 1 by rw [← map_pow,hz.pow_eq_one,map_one]) (by positivity))
  rw [map_sub,map_inv₀,hu,map_sub,starRingEnd_self_apply] at ht
  apply z_ne L r z hz
  apply g.injective
  change g z = g (z⁻¹)
  rw [map_inv₀,hu]
  linear_combination -ht / 2

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
lemma sine_aut (L : Type*) [Field L] [NumberField L] (r : ℕ)
    [IsCyclotomicExtension {2^(r+2)} ℚ L] (z : L)
    (hz : IsPrimitiveRoot z (2 ^ (r + 2))) : ∃ σ : Gal(L/ℚ), σ z = -z⁻¹ := by
  have ht : IsPrimitiveRoot ((z⁻¹)^(2^(r+1))) 2 := by
    have h := hz.inv.pow_of_dvd (p := 2^(r+1)) (by positivity)
      (pow_dvd_pow _ (Nat.le_succ _))
    rwa [show 2^(r+2) = 2*2^(r+1) by rw [pow_succ'],Nat.mul_div_cancel _ (by positivity)] at h
  have hodd : Odd (2^(r+1)+1) := ⟨2^r,by rw [pow_succ];ring⟩
  have hμ : IsPrimitiveRoot (-z⁻¹) (2^(r+2)) := by
    have h := hz.inv.pow_of_coprime _ (hodd.coprime_two_right.pow_right (r+2))
    rwa [pow_succ, ht.eq_neg_one_of_two_right, neg_one_mul] at h
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos (2^(r+2)))
  have hm : minpoly ℚ (hz.powerBasis ℚ).gen = minpoly ℚ (hμ.powerBasis ℚ).gen := by
    rw [IsPrimitiveRoot.powerBasis_gen,IsPrimitiveRoot.powerBasis_gen,
      ← hz.minpoly_eq_cyclotomic_of_irreducible hirr,← hμ.minpoly_eq_cyclotomic_of_irreducible hirr]
  refine ⟨(hz.powerBasis ℚ).equivOfMinpoly (hμ.powerBasis ℚ) hm, ?_⟩
  simpa only [IsPrimitiveRoot.powerBasis_gen] using
    (hz.powerBasis ℚ).equivOfMinpoly_gen (hμ.powerBasis ℚ) hm
end NFComplex
