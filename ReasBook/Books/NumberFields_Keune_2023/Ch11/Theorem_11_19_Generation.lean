/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Indices
public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Lifting
public import Mathlib.NumberTheory.Cyclotomic.Basic

@[expose] public noncomputable section
open IsLocalRing IsDedekindDomain Polynomial Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false

lemma primitive_lift (B : Type*) [CommRing B] [IsLocalRing B] [Finite (ResidueField B)]
    [IsAdicComplete (maximalIdeal B) B] :
    ∃ ζ : B, IsPrimitiveRoot ζ (Nat.card (ResidueField B) - 1) ∧
      IsPrimitiveRoot (residue B ζ) (Nat.card (ResidueField B) - 1) := by
  obtain ⟨ζ,hz,hr⟩ := lift_root B
  refine ⟨ζ,⟨hz,fun l hl => hr.dvd_of_pow_eq_one l ?_⟩,hr⟩
  rw [← map_pow,hl,map_one]

set_option maxHeartbeats 1000000 in
lemma generates (k l : Type*) [Field k] [Field l] [Algebra k l] [Finite l] {z : l}
    (hz : IsPrimitiveRoot z (Nat.card l - 1)) : Algebra.adjoin k {z} = ⊤ := by
  haveI : NeZero (Nat.card l - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)⟩
  letI := Fintype.ofFinite l
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · exact hx.symm ▸ (Algebra.adjoin k {z}).zero_mem
  obtain ⟨i,-,rfl⟩ := hz.eq_pow_of_pow_eq_one (show x ^ (Nat.card l - 1) = 1 by
    rw [Nat.card_eq_fintype_card];exact FiniteField.pow_card_sub_one_eq_one x hx)
  exact (Algebra.adjoin k {z}).pow_mem (Algebra.self_mem_adjoin_singleton k z) i

variable (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.IsTorsionFree A B]

set_option maxHeartbeats 1000000 in
lemma ideal_map (he : (maximalIdeal B).ramificationIdx A = 1) :
    (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
  let p := maximalIdeal A
  let P := maximalIdeal B
  have hp : p ≠ ⊥ := (IsDiscreteValuationRing.maximalIdeal A).ne_bot
  have hm : p.map (algebraMap A B) ≤ P :=
    Ideal.map_le_iff_le_comap.mpr (Ideal.liesOver_iff P p |>.mp inferInstance).le
  have h1 : p.ramificationIdx' P = 1 :=
    (Ideal.ramificationIdx'_eq_ramificationIdx p P hp).trans he
  obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr hm
  have ha' : a = ⊤ := by
    by_contra h
    apply (Ideal.ramificationIdx'_ne_one_iff hm).mpr _ h1
    rw [pow_two,ha]
    exact Ideal.mul_mono_right (IsLocalRing.le_maximalIdeal h)
  rw [ha',Ideal.mul_top] at ha
  exact ha

set_option maxHeartbeats 1000000 in
lemma integral_generator [Module.Finite A B] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField B)] (he : (maximalIdeal B).ramificationIdx A = 1) :
    ∃ ζ : B, IsPrimitiveRoot ζ (Nat.card (ResidueField B) - 1) ∧ Algebra.adjoin A {ζ} = ⊤ := by
  have hm := ideal_map A B he
  haveI : IsAdicComplete (maximalIdeal B) B := hm ▸ complete_map A B (maximalIdeal A)
  obtain ⟨ζ,hζ,hr⟩ := primitive_lift B
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have him : Irreducible (algebraMap A B π) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,← hm,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ, Ideal.map_span,
      Set.image_singleton]
  refine ⟨ζ,hζ,NumberField.LocalField.adjoin_eq_top_of_residue_generator_and_uniformizer
    (hm.trans_ne (IsDiscreteValuationRing.maximalIdeal B).ne_bot) ζ
    (generates _ _ hr) (C π) ?_⟩
  simpa using him
end NFLift
