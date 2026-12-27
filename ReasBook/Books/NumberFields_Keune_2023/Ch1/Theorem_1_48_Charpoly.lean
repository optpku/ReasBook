/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import NumberFields_Keune_2023.Ch1.Definition_1_40
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

@[expose] public section

open IntermediateField Polynomial

universe u v w

namespace Algebra

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem charpoly_eq_minpoly_pow (α : L) :
    Algebra.charpoly K α = minpoly K α ^ Module.finrank K⟮α⟯ L :=
  by
  classical
  let S := K⟮α⟯
  let g : S := IntermediateField.AdjoinSimple.gen K α
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) α)
  let ι := Module.Free.ChooseBasisIndex S L
  let b := Module.Free.chooseBasis S L
  let A := Algebra.leftMulMatrix pb.basis pb.gen
  have hA : A.charpoly = minpoly K α := by
    dsimp only [A]
    rw [charpoly_leftMulMatrix, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen]
  have hgen : algebraMap S L pb.gen = α := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  rw [Algebra.charpoly_apply, ← LinearMap.charpoly_toMatrix _ (pb.basis.smulTower b)]
  change (Algebra.leftMulMatrix (pb.basis.smulTower b) α).charpoly = _
  have hmat := congrArg (Algebra.leftMulMatrix (pb.basis.smulTower b)) hgen
  rw [← hmat, Algebra.smulTower_leftMulMatrix_algebraMap]
  have hblock : (Matrix.blockDiagonal (fun _ : ι ↦ A)).charmatrix =
      Matrix.blockDiagonal (fun _ : ι ↦ A.charmatrix) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases h : j = l
    · subst l
      by_cases h' : i = k
      · subst k
        simp [Matrix.charmatrix_apply_eq, Matrix.blockDiagonal_apply]
      · rw [Matrix.charmatrix_apply_ne _ _ _ (fun hpair ↦ h' (congrArg Prod.fst hpair))]
        simp [Matrix.charmatrix_apply_ne _ _ _ h', Matrix.blockDiagonal_apply]
    · rw [Matrix.charmatrix_apply_ne _ _ _ (fun hpair ↦ h (congrArg Prod.snd hpair))]
      simp [Matrix.blockDiagonal_apply, h]
  change (Matrix.blockDiagonal (fun _ : ι ↦ A)).charmatrix.det = _
  rw [hblock, Matrix.det_blockDiagonal]
  rw [Finset.prod_const, Finset.card_univ]
  change A.charpoly ^ Fintype.card ι = _
  rw [hA, Module.finrank_eq_card_chooseBasisIndex S L]

theorem charpoly_eq_prod_embeddings (E : Type w) [Field E] [Algebra K E] [IsAlgClosed E]
    [Algebra.IsSeparable K L] (α : L) :
    (Algebra.charpoly K α).map (algebraMap K E) =
      ∏ σ : L →ₐ[K] E, (Polynomial.X - Polynomial.C (σ α)) :=
  by
  classical
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsSeparable.isIntegral K α)
  have hgen : algebraMap K⟮α⟯ L pb.gen = α := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hmp : minpoly K pb.gen = minpoly K α := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  rw [charpoly_eq_minpoly_pow, Polynomial.map_pow]
  have hmonic : ((minpoly K α).map (algebraMap K E)).Monic :=
    (minpoly.monic (Algebra.IsSeparable.isIntegral K α)).map _
  have hroots : ((minpoly K α).aroots E).Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K α))
  letI : Fintype (K⟮α⟯ →ₐ[K] E) := PowerBasis.AlgHom.fintype pb
  have hfac : (minpoly K α).map (algebraMap K E) =
      ∏ σ : K⟮α⟯ →ₐ[K] E, (Polynomial.X - Polynomial.C (σ pb.gen)) := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic hmonic]
    symm
    rw [← Fintype.prod_equiv pb.liftEquiv'.symm
      (fun x ↦ Polynomial.X - Polynomial.C (x : E))
      (fun σ : K⟮α⟯ →ₐ[K] E ↦ Polynomial.X - Polynomial.C (σ pb.gen))]
    · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val]
      have hr : ((minpoly K pb.gen).aroots E).Nodup := hmp.symm ▸ hroots
      rw [Multiset.dedup_eq_self.mpr hr, hmp]
      intro r
      rfl
    · intro x
      rw [← PowerBasis.liftEquiv'_apply_coe, Equiv.apply_symm_apply]
  rw [hfac]
  conv_rhs => arg 2; ext σ; rw [← hgen]
  symm
  rw [Fintype.prod_equiv algHomEquivSigma (fun σ : L →ₐ[K] E ↦ _)
      (fun σ ↦ Polynomial.X - Polynomial.C (σ.1 pb.gen)),
    ← Finset.univ_sigma_univ, Finset.prod_sigma, ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun σ _ ↦ ?_
    letI : Algebra K⟮α⟯ E := σ.toRingHom.toAlgebra
    simp_rw [Finset.prod_const]
    congr
    exact AlgHom.card K⟮α⟯ L E
  · intro σ
    rfl

end Algebra
