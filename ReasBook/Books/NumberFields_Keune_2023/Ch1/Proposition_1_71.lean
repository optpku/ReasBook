/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

noncomputable section

@[expose] public section

open Polynomial

open scoped IntermediateField

universe u v

namespace Algebra

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

theorem discr_minpoly_eq_signed_norm [Module.Finite K L] [Algebra.IsSeparable K L]
    (pb : PowerBasis K L) :
    (minpoly K pb.gen).discr =
      (-1) ^ (Module.finrank K L * (Module.finrank K L - 1) / 2) *
        norm K (aeval pb.gen (minpoly K pb.gen).derivative) := by
  classical
  let E := AlgebraicClosure L
  let f := minpoly K pb.gen
  let φ := algebraMap K E
  let n := Module.finrank K L
  have hd : f.natDegree = n := pb.natDegree_minpoly.trans pb.finrank.symm
  have hdeg : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (hd.symm ▸ Module.finrank_pos)
  have hm : f.Monic := minpoly.monic pb.isIntegral_gen
  have hr :=
    Polynomial.resultant_eq_prod_eval (f.map φ) (f.derivative.map φ) (f.natDegree - 1)
      (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_derivative_le f))
      (IsAlgClosed.splits _)
  have hnorm : φ (norm K (aeval pb.gen f.derivative)) =
      ((f.map φ).roots.map (f.derivative.map φ).eval).prod := by
    rw [Algebra.norm_eq_prod_embeddings K E]
    rw [Fintype.prod_equiv pb.liftEquiv'
      (fun σ : L →ₐ[K] E ↦ σ (aeval pb.gen f.derivative))
      (fun r ↦ (f.derivative.map φ).eval r)]
    · have hu : (f.aroots E).Nodup := Polynomial.nodup_roots
          (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K pb.gen))
      rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod,
        Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hu]
      intro r
      rfl
    · intro σ
      rw [PowerBasis.liftEquiv'_apply_coe, Polynomial.eval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply σ pb.gen f.derivative).symm
  rw [Polynomial.natDegree_map_eq_of_injective φ.injective, Polynomial.resultant_map_map,
    (hm.map φ).leadingCoeff, one_pow, one_mul, ← hnorm,
    Polynomial.resultant_deriv hdeg, hm.leadingCoeff, mul_one, hd] at hr
  have h := φ.injective hr
  change (-1 : K) ^ (n * (n - 1) / 2) * f.discr = norm K (aeval pb.gen f.derivative) at h
  change f.discr = (-1 : K) ^ (n * (n - 1) / 2) * norm K (aeval pb.gen f.derivative)
  rw [← h, ← mul_assoc, ← mul_pow]
  simp

theorem discr_powerBasis_eq_signed_norm [Module.Finite K L] [Algebra.IsSeparable K L]
    (pb : PowerBasis K L) :
    discr K pb.basis =
      (-1) ^ (Module.finrank K L * (Module.finrank K L - 1) / 2) *
        norm K (aeval pb.gen (minpoly K pb.gen).derivative) := Algebra.discr_powerBasis_eq_norm K pb

theorem discr_pow_eq_signed_norm [Module.Finite K L] [Algebra.IsSeparable K L] {α : L}
    (hα : K⟮α⟯ = ⊤) :
    discr K (fun i : Fin (minpoly K α).natDegree ↦ α ^ (i : ℕ)) =
      (-1) ^ (Module.finrank K L * (Module.finrank K L - 1) / 2) *
        norm K (aeval α (minpoly K α).derivative) := by
  let hInt : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let hTop := Algebra.adjoin_eq_top_of_primitive_element hInt.isAlgebraic hα
  let pb := PowerBasis.ofAdjoinEqTop hInt hTop
  have hrepr : ⇑pb.basis = fun i : Fin (minpoly K α).natDegree ↦ α ^ (i : ℕ) := by
    funext i
    rw [PowerBasis.basis_eq_pow, PowerBasis.ofAdjoinEqTop_gen]
  have h := discr_powerBasis_eq_signed_norm pb
  have hg : pb.gen = α := PowerBasis.ofAdjoinEqTop_gen _ _
  rw [hg] at h
  exact (congrArg (discr K) hrepr.symm).trans h

end Algebra
