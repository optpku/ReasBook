/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Proposition 7.29 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace Ideal

universe u v w

variable {R : Type u} {K : Type v} {L : Type w}
variable [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

open scoped Matrix

private theorem discriminant_smul_le_mul_aux (A B : IntermediateField K L)
    (hLD : A.LinearDisjoint B) (hsup : A ⊔ B = ⊤) :
    discriminant R K B • (integralClosure R L).toSubmodule ≤
      ((integralClosure R A).map (IsScalarTower.toAlgHom R A.toSubalgebra L)).toSubmodule *
        ((integralClosure R B).map (IsScalarTower.toAlgHom R B.toSubalgebra L)).toSubmodule := by
  classical
  letI : IsScalarTower R A L := IsScalarTower.to₁₃₄ R K A L
  letI : IsScalarTower R B L := IsScalarTower.to₁₃₄ R K B L
  let T := ((integralClosure R A).map (IsScalarTower.toAlgHom R A.toSubalgebra L)).toSubmodule *
        ((integralClosure R B).map (IsScalarTower.toAlgHom R B.toSubalgebra L)).toSubmodule
  change discriminant R K B • (integralClosure R L).toSubmodule ≤ T
  have hsup' : A.toSubalgebra ⊔ B.toSubalgebra = ⊤ := by
    simpa [IntermediateField.sup_toSubalgebra_of_isAlgebraic_right] using
      congrArg IntermediateField.toSubalgebra hsup
  apply Submodule.smul_le.mpr
  intro r hr z hz
  change IsIntegral R z at hz
  rw [discriminant_def] at hr
  induction hr using Submodule.span_induction with
  | zero => simpa using T.zero_mem
  | add x y hx hy ihx ihy => rw [add_smul]; exact T.add_mem ihx ihy
  | smul x y hy ih => rw [smul_eq_mul, mul_smul]; exact T.smul_mem x ih
  | mem r hr =>
      obtain ⟨b,hb,hr⟩ := hr
      let C := hLD.basisOfBasisRight hsup' b
      have hC (i : Fin (Module.finrank K B)) : IsIntegral R (C i) := by
        rw [hLD.basisOfBasisRight_apply]
        exact (hb i).algebraMap
      have hm : Algebra.traceMatrix A C =
          (Algebra.traceMatrix K b).map (algebraMap K A) := by
        ext i j
        simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, C,
          hLD.basisOfBasisRight_apply, Matrix.map_apply, ← map_mul, hLD.trace_algebraMap hsup]
      have hd : (Algebra.traceMatrix A C).det = algebraMap R A r := by
        rw [hm]
        change ((algebraMap K A).mapMatrix (Algebra.traceMatrix K b)).det = _
        rw [← RingHom.map_det, ← Algebra.discr_def, ← hr, ← IsScalarTower.algebraMap_apply]
      let t := fun i ↦ Algebra.trace A L (z * C i)
      have hc (i : Fin (Module.finrank K B)) :
          IsIntegral R (C.repr (r • z) i) := by
        have hinv : IsUnit (Algebra.traceMatrix A C).det :=
          Algebra.discr_isUnit_of_basis A C
        have H : (Algebra.traceMatrix A C).det • (Algebra.traceMatrix A C) *ᵥ (C.equivFun z) =
            (Algebra.traceMatrix A C).det • t := by
          congr
          exact Algebra.traceMatrix_of_basis_mulVec _ _
        have hcr := Matrix.mulVec_cramer (Algebra.traceMatrix A C) t
        rw [← H, ← Matrix.mulVec_smul] at hcr
        replace hcr := congrArg (Matrix.mulVec (Algebra.traceMatrix A C)⁻¹) hcr
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec, Matrix.one_mulVec] at hcr
        have he : C.repr (r • z) i = (Matrix.cramer (Algebra.traceMatrix A C) t) i := by
          rw [← IsScalarTower.algebraMap_smul A, ← hd, map_smul]
          exact (congrFun hcr i).symm
        rw [he, Matrix.cramer_apply]
        apply IsIntegral.det
        intro j k
        by_cases hk : k = i
        · simp only [Matrix.updateCol_apply, hk, if_true, t]
          exact Algebra.isIntegral_trace (hz.mul (hC j))
        · simp only [Matrix.updateCol_apply, hk, if_false,
            Algebra.traceMatrix_apply, Algebra.traceForm_apply]
          exact Algebra.isIntegral_trace ((hC j).mul (hC k))
      rw [← C.sum_repr (r • z)]
      apply T.sum_mem
      intro i hi
      rw [Algebra.smul_def, hLD.basisOfBasisRight_apply]
      apply Submodule.mul_mem_mul
      · exact ⟨C.repr (r • z) i, hc i, rfl⟩
      · exact ⟨b i, hb i, rfl⟩

theorem discriminant_add_smul_le_mul (L₁ L₂ : IntermediateField K L)
    (hsup : L₁ ⊔ L₂ = ⊤)
    (hfin : Module.finrank K L = Module.finrank K L₁ * Module.finrank K L₂) :
    (discriminant R K L₁ + discriminant R K L₂) • (integralClosure R L).toSubmodule ≤
      ((integralClosure R L₁).map (IsScalarTower.toAlgHom R L₁.toSubalgebra L)).toSubmodule *
        ((integralClosure R L₂).map (IsScalarTower.toAlgHom R L₂.toSubalgebra L)).toSubmodule := by
  have hLD : L₁.LinearDisjoint L₂ := by
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    rwa [hsup, IntermediateField.finrank_top']
  rw [add_smul]
  apply sup_le
  · simpa only [mul_comm] using discriminant_smul_le_mul_aux (R := R) L₂ L₁ hLD.symm (by rwa [sup_comm])
  · exact discriminant_smul_le_mul_aux (R := R) L₁ L₂ hLD hsup

end Ideal
