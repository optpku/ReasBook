/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.SplittingTransport
public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.SplittingDensity
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import NumberFields_Keune_2023.Ch8.Remark_8_96
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

universe u

open scoped Topology NumberField

namespace NumberField
open Module

set_option maxHeartbeats 1800000 in
lemma split_density (K E : Type*) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [Algebra (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (F : IntermediateField K E) [IsGalois K F] :
    HasDirichletDensity K {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p F}
      (1 / (finrank K F : ℝ)) := by
  have h : {p : Ideal (𝓞 K) | p.IsMaximal ∧ Ideal.SplitsCompletely p F} =
      fullPrimes K F := by
    ext p
    change (p.IsMaximal ∧ Ideal.SplitsCompletely p F) ↔
      (p.IsMaximal ∧ (p.primesOver (𝓞 F)).ncard = finrank K F)
    refine and_congr_right fun hp => ?_
    haveI : p.IsMaximal := hp
    exact split_full_iff K E F p
  rw [h]
  exact full_density K F

set_option maxHeartbeats 1800000 in
theorem hasDirichletDensity_splitsCompletely (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] :
    HasDirichletDensity K (splitsCompletelyPrimes K L) (1 / (Module.finrank K L : ℝ)) := by
  haveI : IsGalois K (⊤ : IntermediateField K L) :=
    IsGalois.of_algEquiv (IntermediateField.topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L).symm
  have hh := split_density K L (⊤ : IntermediateField K L)
  rw [(IntermediateField.topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L).toLinearEquiv.finrank_eq] at hh
  exact hh

end NumberField
