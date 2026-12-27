/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IntermediateField
open IsDedekindDomain Module IntermediateField
namespace NumberField.NFAuxiliary
set_option backward.isDefEq.respectTransparency false
variable {Ω : Type u} [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω]

lemma degree {n : ℕ} [NeZero n] {x : Ω} (hx : IsPrimitiveRoot x n) :
    finrank ℚ ℚ⟮x⟯ = n.totient := by
  letI := hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))

set_option maxHeartbeats 1800000 in
lemma separate {m n : ℕ} [NeZero m] [NeZero n] {x y : Ω}
    (hx : IsPrimitiveRoot x m) (hy : IsPrimitiveRoot y n) (hc : m.Coprime n) :
    ℚ⟮x⟯ ⊓ ℚ⟮y⟯ = ⊥ := by
  letI := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  letI := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) y)
  let A := ℚ⟮x⟯
  let B := ℚ⟮y⟯
  have hz := hx.pow_mul_pow_lcm hy (NeZero.ne m) (NeZero.ne n)
  rw [hc.lcm_eq_mul] at hz
  have h : ∃ z : Ω, IsPrimitiveRoot z (m*n) ∧ ℚ⟮z⟯ ≤ A ⊔ B := by
    refine ⟨_,hz,adjoin_simple_le_iff.mpr ?_⟩
    exact mul_mem (pow_mem ((show A ≤ A ⊔ B from le_sup_left) (mem_adjoin_simple_self ℚ x)) _)
      (pow_mem ((show B ≤ A ⊔ B from le_sup_right) (mem_adjoin_simple_self ℚ y)) _)
  obtain ⟨z,hz,h⟩ := h
  apply LinearDisjoint.inf_eq_bot
  apply LinearDisjoint.of_finrank_sup
  refine le_antisymm (finrank_sup_le _ _) ?_
  rw [degree hx,degree hy,← Nat.totient_mul hc,← degree hz]
  exact finrank_le_of_le_right h
set_option maxHeartbeats 1800000 in
lemma lift_disjoint {K : Type u} [Field K] [NumberField K] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (E : IntermediateField K Ω) [FiniteDimensional K E]
    {n : ℕ} [NeZero n] {x : Ω} (hx : IsPrimitiveRoot x n)
    (h : ℚ⟮x⟯ ⊓ E.restrictScalars ℚ = ⊥) : K⟮x⟯ ⊓ E = ⊥ := by
  have hxq := Algebra.IsIntegral.isIntegral (R := ℚ) x
  have hxk := Algebra.IsIntegral.isIntegral (R := K) x
  letI := adjoin.finiteDimensional hxq
  letI := adjoin.finiteDimensional hxk
  letI := hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  letI : IsGalois ℚ ℚ⟮x⟯ := IsCyclotomicExtension.isGalois {n} ℚ _
  letI : FiniteDimensional ℚ (E.restrictScalars ℚ) := Module.Finite.trans K E
  letI : FiniteDimensional ℚ ((K⟮x⟯ ⊔ E).restrictScalars ℚ) := Module.Finite.trans K ↥(K⟮x⟯ ⊔ E)
  have hd := (LinearDisjoint.of_inf_eq_bot h).finrank_sup
  have hle : ℚ⟮x⟯ ⊔ E.restrictScalars ℚ ≤ (K⟮x⟯ ⊔ E).restrictScalars ℚ := by
    refine sup_le (adjoin_simple_le_iff.mpr ?_) ?_
    · exact (show K⟮x⟯ ≤ K⟮x⟯ ⊔ E from le_sup_left) (mem_adjoin_simple_self K x)
    · exact fun _ hy => (show E ≤ K⟮x⟯ ⊔ E from le_sup_right) hy
  have hf := finrank_le_of_le_right hle
  rw [hd] at hf
  change finrank ℚ ℚ⟮x⟯ * finrank ℚ E ≤ finrank ℚ ↥(K⟮x⟯ ⊔ E) at hf
  have hh : finrank K K⟮x⟯ ≤ finrank ℚ ℚ⟮x⟯ := by
    rw [adjoin.finrank hxk,adjoin.finrank hxq]
    have hne := (minpoly.monic hxq).map (algebraMap ℚ K)
    simpa using Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ℚ K x) hne.ne_zero
  apply LinearDisjoint.inf_eq_bot
  apply LinearDisjoint.of_finrank_sup
  refine le_antisymm (finrank_sup_le _ _) ?_
  apply le_of_mul_le_mul_left _ (Module.finrank_pos (R := ℚ) (M := K))
  rw [finrank_mul_finrank, mul_left_comm,finrank_mul_finrank]
  exact le_trans (Nat.mul_le_mul_right _ hh) hf
end NumberField.NFAuxiliary
