/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public noncomputable section
universe u v w
open scoped Pointwise
open Module Finset
namespace Subgroup.NFTransfer
set_option backward.isDefEq.respectTransparency false

variable {ι : Type u} [Fintype ι] {R : Type v} [CommRing R]
  {M : Type w} [AddCommGroup M] [Module R M]

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- A square matrix of relations kills each generator after multiplication
by its determinant. No freeness assumption on the target module is needed. -/
lemma adjoint (A : Matrix ι ι R) (d : ι → M)
    (h : ∀ j, ∑ i, A i j • d i = 0) (k : ι) : A.det • d k = 0 := by
  classical
  calc
    A.det • d k = ∑ i, (A * A.adjugate) i k • d i := by
      rw [Matrix.mul_adjugate]
      simp [Matrix.one_apply,ite_smul]
    _ = ∑ j, A.adjugate j k • ∑ i, A i j • d i := by
      simp only [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm,mul_smul]
    _ = 0 := by simp [h]

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- A full-rank lattice of integral relations has a basis whose determinant
computes the index, with either orientation allowed. -/
lemma relation_basis (P : AddSubgroup (ι → ℤ)) [P.FiniteIndex] :
    ∃ b : ι → ι → ℤ, (∀ j, b j ∈ P) ∧
      (Matrix.of (fun i j => b j i)).det.natAbs = P.index := by
  letI : Module.Free ℤ P := inferInstanceAs (Module.Free ℤ P.toIntSubmodule)
  letI : Module.Finite ℤ P := inferInstanceAs (Module.Finite ℤ P.toIntSubmodule)
  have hh : finrank ℤ P = Fintype.card ι := by
    rw [AddSubgroup.finrank_eq_of_finiteIndex]
    exact Module.finrank_eq_card_basis (Pi.basisFun ℤ ι)
  let B := (Module.finBasisOfFinrankEq ℤ P hh).reindex (Fintype.equivFin ι).symm
  refine ⟨fun i => (B i).val,fun j => (B j).property,?_⟩
  rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ ι) P B,Module.Basis.det_apply]
  congr 2

end Subgroup.NFTransfer
