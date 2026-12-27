/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Int.ModEq
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.NumberTheory.Multiplicity

/-! # Proposition 1.45 · Keune, *Number Fields* -/

@[expose] public section

universe u

open scoped NumberField

namespace NumberField

theorem discr_emod_four_eq_zero_or_one (K : Type u) [Field K] [NumberField K] :
    discr K % 4 = 0 ∨ discr K % 4 = 1 := by
  classical
  let E := AlgebraicClosure ℚ
  letI : Algebra ℚ E := @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)
  letI : IsAlgClosure ℚ E := AlgebraicClosure.instIsAlgClosure ℚ
  letI : _root_.IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let b := integralBasis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let e : ι ≃ (K →ₐ[ℚ] E) := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans (AlgHom.card ℚ K E).symm)
  let A := Algebra.embeddingsMatrixReindex ℚ E b e
  let term (τ : Equiv.Perm ι) := ∏ i, A (τ i) i
  let q := ∑ τ : Equiv.Perm ι, if Equiv.Perm.sign τ = 1 then 0 else term τ
  have hentry (i j : ι) : IsIntegral ℤ (A i j) := by
    change IsIntegral ℤ (e j (integralBasis K i))
    rw [integralBasis_apply]
    exact (RingOfIntegers.isIntegral_coe _).map (e j)
  have hterm (τ : Equiv.Perm ι) : IsIntegral ℤ (term τ) :=
    IsIntegral.prod _ fun i _ ↦ hentry (τ i) i
  have hpermint : IsIntegral ℤ A.permanent := IsIntegral.sum _ fun τ _ ↦ hterm τ
  have hqint : IsIntegral ℤ q := by
    apply IsIntegral.sum
    intro τ _
    split
    · exact isIntegral_zero
    · exact hterm τ
  have hfixed (σ : Gal(E/ℚ)) : σ A.permanent = A.permanent := by
    let π := (e.trans ((AlgEquiv.refl : K ≃ₐ[ℚ] K).arrowCongr σ)).trans e.symm
    have heq (i j : ι) : σ (A i j) = A i (π j) := by
      change σ (e j (b i)) = (e (e.symm _)) (b i)
      rw [e.apply_symm_apply]
      rfl
    calc
      σ A.permanent = (A.submatrix id π).permanent := by
        simp only [Matrix.permanent, map_sum, map_prod, heq, Matrix.submatrix_apply, id_eq]
      _ = A.permanent := Matrix.permanent_permute_rows π A
  obtain ⟨p₀, hp₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed A.permanent).mpr hfixed
  have hpint : IsIntegral ℤ p₀ := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ E).injective).mp
    rwa [hp₀]
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hpint
  have hP : (p : E) = A.permanent := by
    rw [← hp₀, ← hp, ← IsScalarTower.algebraMap_apply]
    rfl
  have hdet : A.det = A.permanent - 2 * q := by
    rw [Matrix.det_apply, Matrix.permanent, show 2 * q = _ from Finset.mul_sum ..,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
    · simp [h]
    · simp [h, term, Units.smul_def]
      ring
  have hd : (discr K : E) = (p - 2 * q)^2 := by
    calc
      (discr K : E) = algebraMap ℚ E (discr K : ℚ) := by norm_num
      _ = A.det ^ 2 := by rw [coe_discr]; exact Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E b e
      _ = _ := by rw [hdet, hP]
  let r : ℚ := ((discr K : ℚ) - (p : ℚ)^2) / 4
  have hr : algebraMap ℚ E r = q^2 - (p : E)*q := by
    dsimp [r]
    simp only [map_div₀, map_sub, map_intCast, map_pow, map_ofNat]
    rw [hd]
    ring
  have hrint : IsIntegral ℤ r := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ E).injective).mp
    rw [hr, hP]
    exact (hqint.pow 2).sub (hpermint.mul hqint)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrint
  change (z : ℚ) = ((discr K : ℚ) - (p : ℚ)^2)/4 at hz
  have hdZ : discr K = p^2 + 4*z := by
    exact_mod_cast (show (discr K : ℚ) = (p : ℚ)^2 + 4*(z : ℚ) by linarith)
  rw [hdZ, Int.add_mul_emod_self_left]
  rcases Int.even_or_odd p with ⟨k, hk⟩ | h
  · left
    rw [hk, show (k+k)^2 = 4*k^2 by ring]
    simp
  · exact Or.inr (Int.sq_mod_four_eq_one_of_odd h)

theorem discr_modEq_four_zero_or_one (K : Type u) [Field K] [NumberField K] :
    discr K ≡ 0 [ZMOD 4] ∨ discr K ≡ 1 [ZMOD 4] := by
  simpa only [Int.ModEq, Int.zero_emod, show (1 : ℤ) % 4 = 1 by decide] using discr_emod_four_eq_zero_or_one K

end NumberField
