/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Tactic.NoncommRing
public import NumberFields_Keune_2023.Ch15.Lemma_15_123_Augmentation
public import NumberFields_Keune_2023.Ch15.Lemma_15_125_SubgroupAugmentation
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Lemma 15.71 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u

namespace MonoidAlgebra

variable (G : Type u) [Group G]

def augmentationSubmoduleCotangentEquiv (H : Subgroup G) [Finite G] :
    augmentationSubmoduleCotangent G H ≃ₗ[ℤ] augmentationSubmoduleSupQuotient G H :=
  (Submodule.quotEquivOfEq _ _
      (by rw [← Submodule.comap_inf, augmentationSubmodule_inf_mul_eq_sq G H])).trans
    (LinearMap.quotientInfEquivSupQuotient (augmentationSubmodule G H)
      (augmentationSubmoduleMul G H))

/-- The isomorphism `augmentationSubmoduleCotangentEquiv` is the map on quotients induced by the
inclusion `I(H) ↪ I(H) + I(H)I(G)`: the class of `x ∈ I(H)` is sent to the class of its image
`Submodule.inclusion le_sup_left x`. -/
theorem augmentationSubmoduleCotangentEquiv_apply (H : Subgroup G) [Finite G]
    (x : augmentationSubmodule G H) :
    augmentationSubmoduleCotangentEquiv G H (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk (Submodule.inclusion le_sup_left x) := by
  rfl

end MonoidAlgebra
