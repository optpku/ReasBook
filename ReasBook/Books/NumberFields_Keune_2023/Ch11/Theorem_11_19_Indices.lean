/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Valuations

@[expose] public noncomputable section
open scoped WithZero
open IsLocalRing IsDedekindDomain Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false
variable (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.IsTorsionFree A B]
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra A F] [IsFractionRing A F] [Algebra B E] [IsFractionRing B E]
    [Algebra A E] [IsScalarTower A F E] [IsScalarTower A B E]

set_option maxHeartbeats 950000 in
lemma power (x : F) :
    (IsDiscreteValuationRing.maximalIdeal B).valuation E (algebraMap F E x) =
    ((IsDiscreteValuationRing.maximalIdeal A).valuation F x) ^ (maximalIdeal B).ramificationIdx A := by
  let p := IsDiscreteValuationRing.maximalIdeal A
  let q := IsDiscreteValuationRing.maximalIdeal B
  haveI : q.asIdeal.LiesOver p.asIdeal :=
    inferInstanceAs ((maximalIdeal B).LiesOver (maximalIdeal A))
  have h := p.valuation_liesOver E q x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ p.ne_bot] at h
  exact h.symm

set_option maxHeartbeats 950000 in
lemma ef [Module.Finite A B] [FiniteDimensional F E] :
    (maximalIdeal B).ramificationIdx A * finrank (ResidueField A) (ResidueField B) =
      finrank F E := by
  have hpbot : maximalIdeal A ≠ ⊥ := (IsDiscreteValuationRing.maximalIdeal A).ne_bot
  have allEq (r : (maximalIdeal A).primesOver B) : r.1 = maximalIdeal B := by
    haveI : r.1.IsPrime := r.2.1
    haveI : r.1.LiesOver (maximalIdeal A) := r.2.2
    have hrbot : r.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hpbot r.2
    exact IsLocalRing.eq_maximalIdeal (r.2.1.isMaximal hrbot)
  let r₀ : (maximalIdeal A).primesOver B := ⟨maximalIdeal B,inferInstance,inferInstance⟩
  letI : Unique ((maximalIdeal A).primesOver B) :=
    ⟨⟨r₀⟩, fun r => Subtype.ext (allEq r)⟩
  letI : Module.Flat A B := inferInstance
  have hh := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal A) B
  rw [Fintype.sum_unique] at hh
  change (maximalIdeal B).ramificationIdx A * (maximalIdeal B).inertiaDeg A = finrank A B at hh
  rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A) (maximalIdeal B)] at hh
  rw [Algebra.IsAlgebraic.finrank_of_isFractionRing A F B E]
  exact hh
end NFLift
