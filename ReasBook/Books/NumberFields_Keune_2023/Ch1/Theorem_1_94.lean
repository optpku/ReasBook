/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import NumberFields_Keune_2023.Ch1.Definition_1_89
public import NumberFields_Keune_2023.Ch1.Proposition_1_71

/-! # Theorem 1.43 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

open Module
open scoped NumberField

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

theorem discr_eq_index_sq_mul_discr {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    Algebra.discr ℤ (fun i ↦ (⟨b i, hb i⟩ : 𝓞 K)) =
      ((Submodule.span ℤ (Set.range (fun i ↦ (⟨b i, hb i⟩ : 𝓞 K)))).toAddSubgroup.index : ℤ) ^ 2 *
        NumberField.discr K := by
  let v : ι → 𝓞 K := fun i ↦ ⟨b i, hb i⟩
  let e := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv b)
  let N := Submodule.span ℤ (Set.range v)
  have hv : LinearIndependent ℤ v :=
    LinearIndependent.of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
      (b.linearIndependent.restrict_scalars' ℤ)
  have hidx : N.toAddSubgroup.index = (e.det v).natAbs := by
    have h := AddSubgroup.index_eq_natAbs_det e N.toAddSubgroup (Basis.span hv)
    rw [h]
    congr 2
    funext i
    exact Basis.coe_span_apply hv i
  change Algebra.discr ℤ v = (N.toAddSubgroup.index : ℤ) ^ 2 * discr K
  calc
    Algebra.discr ℤ v = (e.toMatrix v).det ^ 2 * Algebra.discr ℤ e := by
      simpa only [Basis.toMatrix_map_vecMul] using Algebra.discr_of_matrix_vecMul e (e.toMatrix v)
    _ = _ := by rw [hidx, Nat.cast_natAbs, Int.cast_id, sq_abs, Basis.det_apply, discr_eq_discr K e]

theorem discr_minpoly_eq_index_sq_mul_discr (ϑ : K) (hϑ : IsIntegral ℤ ϑ)
    (hgen : Algebra.adjoin ℚ {ϑ} = ⊤) [Algebra.IsSeparable ℚ K] :
    Polynomial.discr (minpoly ℚ ϑ) =
      ((Submodule.span ℤ (Set.range (fun i : Fin (minpoly ℚ ϑ).natDegree ↦
          (⟨ϑ ^ (i : ℕ), hϑ.pow i⟩ : 𝓞 K)))).toAddSubgroup.index : ℤ) ^ 2 *
        NumberField.discr K := by
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral ϑ) hgen
  have hg : pb.gen = ϑ := PowerBasis.ofAdjoinEqTop_gen _ _
  have hp (i : Fin (minpoly ℚ ϑ).natDegree) : pb.basis i = ϑ ^ (i : ℕ) := by
    rw [PowerBasis.basis_eq_pow, hg]
  have hi (i : Fin (minpoly ℚ ϑ).natDegree) : IsIntegral ℤ (pb.basis i) := hp i ▸ hϑ.pow i
  let v : Fin (minpoly ℚ ϑ).natDegree → 𝓞 K := fun i ↦ ⟨pb.basis i, hi i⟩
  have hcast : (Algebra.discr ℤ v : ℚ) = Algebra.discr ℚ pb.basis := by
    change algebraMap ℤ ℚ (Algebra.traceMatrix ℤ v).det = (Algebra.traceMatrix ℚ pb.basis).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (v i * v j)).symm
  have hdis := (Algebra.discr_powerBasis_eq_signed_norm pb).trans
    (Algebra.discr_minpoly_eq_signed_norm pb).symm
  rw [hg] at hdis
  have h := congrArg (fun z : ℤ ↦ (z : ℚ)) (discr_eq_index_sq_mul_discr pb.basis hi)
  change (Algebra.discr ℤ v : ℚ) = _ at h
  rw [hcast, hdis] at h
  have he : (fun i ↦ (⟨pb.basis i, hi i⟩ : 𝓞 K)) =
      fun i : Fin (minpoly ℚ ϑ).natDegree ↦ (⟨ϑ ^ (i : ℕ), hϑ.pow i⟩ : 𝓞 K) :=
    funext fun i ↦ Subtype.ext (hp i)
  rw [he] at h
  push_cast at h ⊢
  exact h

end NumberField
