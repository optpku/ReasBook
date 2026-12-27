/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Theorem 7.25 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Module

namespace Ideal

universe u v w x y

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x} {ι : Type y}
variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
variable [IsIntegralClosure S R L] [Module.Finite R S]
variable [Fintype ι] [DecidableEq ι]

theorem exists_mem_discriminant_of_integral_family (v : ι → L)
    (hv : ∀ i, IsIntegral R (v i)) (hcard : Fintype.card ι = finrank K L) :
    ∃ r ∈ discriminant R K L, algebraMap R K r = Algebra.discr K v := by
  classical
  by_cases hi : LinearIndependent K v
  · let c := basisOfLinearIndependentOfCardEqFinrank' v hi hcard
    let e := Fintype.equivFinOfCardEq hcard
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral (K := K) hv)
    refine ⟨r, Ideal.subset_span ⟨c.reindex e, ?_, ?_⟩, hr⟩
    · intro j
      simpa [Module.Basis.reindex_apply, c] using hv (e.symm j)
    · rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
      simpa [c] using hr
  · exact ⟨0, Ideal.zero_mem _, (map_zero _).trans (Algebra.discr_zero_of_not_linearIndependent K hi).symm⟩

private theorem discr_relative_coordinates (b : Basis ι K L) (v : ι → L) :
    Algebra.discr K v = (b.toMatrix v).det ^ 2 * Algebra.discr K b := by
  simpa only [Module.Basis.toMatrix_map_vecMul] using Algebra.discr_of_matrix_vecMul (b : ι → L) (b.toMatrix v)

theorem discriminant_eq_span_iff (α : ι → S) (b : Basis ι K L)
    (hα : ∀ i, algebraMap S L (α i) = b i) (d : R)
    (hd : algebraMap R K d = Algebra.discr K b) :
    discriminant R K L = span {d} ↔ Submodule.span R (Set.range α) = ⊤ :=
  by
    classical
    let f : S →ₗ[R] L := (IsScalarTower.toAlgHom R S L).toLinearMap
    have hcomp : f ∘ α = b := funext hα
    have hrange : f '' Set.range α = Set.range b := by rw [← Set.range_comp, hcomp]
    have hmem (x : S) : x ∈ Submodule.span R (Set.range α) ↔
        ∀ i, b.repr (algebraMap S L x) i ∈ Set.range (algebraMap R K) := by
      rw [← b.mem_span_iff_repr_mem R, ← hrange]
      exact (Submodule.apply_mem_span_image_iff_mem_span (f := f)
        (IsIntegralClosure.algebraMap_injective S R L)).symm
    have hint (x : S) : IsIntegral R (algebraMap S L x) :=
      (IsIntegralClosure.isIntegral_iff (A := S)).mpr ⟨x,rfl⟩
    have hb (i : ι) : IsIntegral R (b i) := hα i ▸ hint (α i)
    have hcard := (Module.finrank_eq_card_basis b).symm
    constructor
    · intro H
      apply eq_top_iff.mpr
      intro x _
      apply (hmem x).mpr
      intro i
      let z := algebraMap S L x
      let v : ι → L := Function.update (b : ι → L) i z
      have hvi (j : ι) : IsIntegral R (v j) := by
        by_cases h : j = i
        · subst j; simpa [v,z] using hint x
        · simpa [v, Function.update_of_ne h] using hb j
      obtain ⟨r,hr,her⟩ := exists_mem_discriminant_of_integral_family (K := K) v hvi hcard
      rw [H, Ideal.mem_span_singleton] at hr
      obtain ⟨a,rfl⟩ := hr
      have hM : (b.toMatrix v).det = b.repr z i := by
        dsimp only [v]
        rw [Module.Basis.toMatrix_update, Module.Basis.toMatrix_self, ← Matrix.cramer_apply, Matrix.cramer_one]
        rfl
      rw [map_mul, hd, discr_relative_coordinates b v, hM, mul_comm (Algebra.discr K b)] at her
      have ha := mul_right_cancel₀ (Algebra.discr_not_zero_of_basis K b) her
      exact IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (n := 2) (by decide)
        (IsIntegrallyClosed.isIntegral_iff.mpr ⟨a,ha⟩)
    · intro H
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro r ⟨c,hc,hr⟩
        let e := Fintype.equivFinOfCardEq hcard
        let c' := c.reindex e.symm
        have hcoeff (i j : ι) : b.toMatrix c' i j ∈ Set.range (algebraMap R K) := by
          obtain ⟨x,hx⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp (hc (e j))
          have hy : x ∈ Submodule.span R (Set.range α) := H ▸ Submodule.mem_top
          simpa [Module.Basis.toMatrix_apply,c',Module.Basis.reindex_apply,hx] using (hmem x).mp hy i
        choose a ha using hcoeff
        let M : Matrix ι ι R := fun i j => a i j
        have hM : (algebraMap R K).mapMatrix M = b.toMatrix c' := Matrix.ext ha
        apply Ideal.mem_span_singleton.mpr
        refine ⟨M.det^2, IsFractionRing.injective R K ?_⟩
        rw [map_mul, map_pow, RingHom.map_det, hM, hd, mul_comm, ← discr_relative_coordinates]
        simpa only [c', Module.Basis.coe_reindex, Algebra.discr_reindex] using hr
      · apply Ideal.span_le.mpr
        rintro y (rfl : y = d)
        obtain ⟨r,hr,he⟩ := exists_mem_discriminant_of_integral_family (K := K) (b : ι → L) hb hcard
        exact (IsFractionRing.injective R K (he.trans hd.symm)) ▸ hr

theorem linearIndependent_of_basis (α : ι → S) (b : Basis ι K L)
    (hα : ∀ i, algebraMap S L (α i) = b i) : LinearIndependent R α :=
  by
    apply LinearIndependent.of_comp ((IsScalarTower.toAlgHom R S L).toLinearMap)
    have h : ((IsScalarTower.toAlgHom R S L).toLinearMap : S → L) ∘ α = b := funext hα
    rw [h]
    exact b.linearIndependent.restrict_scalars' R

end Ideal
