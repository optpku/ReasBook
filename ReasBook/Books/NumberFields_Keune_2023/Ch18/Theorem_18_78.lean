/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_76
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm

/-! # Theorem 18.46 · Keune, *Number Fields* -/

@[expose] public section

open scoped BigOperators NumberField nonZeroDivisors

namespace NumberField

open scoped Classical in
theorem normRelation_prod_absDiscr_zpow_eq_one_18_78
    {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : Subgroup Gal(L/K) →₀ ℤ) (hn : IsNormRelation n) :
    ∏ H ∈ n.support, (Int.natAbs (discr (IntermediateField.fixedField H)) : ℚ) ^
      (n H * (Nat.card H : ℤ)) = 1 := by
  classical
  have hsum : ∑ H ∈ n.support, n H = 0 := by
    change n.sum (fun H a ↦ a • normElement H) = 0 at hn
    let coeff : MonoidAlgebra ℤ Gal(L/K) →+ ℤ :=
      { toFun := fun x ↦ x.coeff 1
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hcoeff (x : MonoidAlgebra ℤ Gal(L/K)) : coeff x = x.coeff 1 := rfl
    have h : coeff (∑ H ∈ n.support, n H • normElement H) = coeff 0 := congrArg coeff hn
    rw [map_sum, map_zero] at h
    simp_rw [map_zsmul, hcoeff, normElement_coeff, Subgroup.one_mem, if_true, zsmul_eq_mul, mul_one] at h
    exact h
  let d (H : Subgroup Gal(L/K)) : FractionalIdeal (𝓞 L)⁰ L :=
    (differentIdeal (𝓞 (IntermediateField.fixedField H)) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)
  have hprod : ∏ H ∈ n.support, FractionalIdeal.absNorm (d H) ^ n H = 1 := by
    have h := congrArg (fun I : FractionalIdeal (𝓞 L)⁰ L ↦ FractionalIdeal.absNorm I)
      (normRelation_prod_differentIdeal_zpow_eq_one_18_76 n hn)
    simpa only [map_prod, map_zpow₀, map_one, d] using h
  let ΔL : ℚ := Int.natAbs (discr L)
  let Δ (H : Subgroup Gal(L/K)) : ℚ := Int.natAbs (discr (IntermediateField.fixedField H))
  have hΔ : ΔL ≠ 0 := by
    dsimp [ΔL]
    exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero L)
  have htower (H : Subgroup Gal(L/K)) :
      ΔL = FractionalIdeal.absNorm (d H) * Δ H ^ Nat.card H := by
    simp only [d, FractionalIdeal.coeIdeal_absNorm]
    have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      (IntermediateField.fixedField H) (𝓞 (IntermediateField.fixedField H)) L (𝓞 L)
    rw [IntermediateField.finrank_fixedField_eq_card H] at h
    change (Int.natAbs (discr L) : ℚ) = _
    unfold Δ
    exact_mod_cast h
  have hfactor (H : Subgroup Gal(L/K)) :
      FractionalIdeal.absNorm (d H) ^ n H *
        Δ H ^ (n H * (Nat.card H : ℤ)) = ΔL ^ n H := by
    calc
      _ = (FractionalIdeal.absNorm (d H) * Δ H ^ Nat.card H) ^ n H := by
        rw [mul_zpow, Int.mul_comm (n H), zpow_mul, zpow_natCast]
      _ = _ := congrArg (fun x : ℚ ↦ x ^ n H) (htower H).symm
  have hconst (s : Finset (Subgroup Gal(L/K))) :
      ∏ H ∈ s, ΔL ^ n H = ΔL ^ (∑ H ∈ s, n H) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert H s hHs ih =>
        rw [Finset.prod_insert hHs, Finset.sum_insert hHs, ih, zpow_add₀ hΔ]
  change (∏ H ∈ n.support, Δ H ^ (n H * (Nat.card H : ℤ))) = 1
  calc
    _ = ∏ H ∈ n.support,
        (FractionalIdeal.absNorm (d H) ^ n H *
          Δ H ^ (n H * (Nat.card H : ℤ))) := by
          rw [Finset.prod_mul_distrib, hprod, one_mul]
    _ = ∏ H ∈ n.support, ΔL ^ n H := Finset.prod_congr rfl fun H _ ↦ hfactor H
    _ = 1 := by rw [hconst, hsum, zpow_zero]

end NumberField
