/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_47_Orders
public import NumberFields_Keune_2023.Ch12.Remark_12_45_IntegerUnits
public import NumberFields_Keune_2023.Ch16.Exercise_16_100_Ramification
public import Mathlib.Algebra.Ring.Subring.Pointwise
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-! # Theorem 12.23 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open CategoryTheory

open scoped Pointwise
open scoped ValuativeRel

universe u v

namespace LocalField

variable {E : Type u} {F : Type v} {G : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field F] [Algebra F E] [CommGroup G] [Fintype G]
  [MulSemiringAction G E] [IsGaloisGroup G F E]

theorem card_homology_normHomCompSub_integerUnits_eq_ramificationIdx
    (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E]) (σ : G)
    (hσ : ∀ x : G, x ∈ Subgroup.zpowers σ) :
    Nat.card (Rep.FiniteCyclicGroup.normHomCompSub (integerUnitsRep hO) σ).homology =
      ramificationIdx F E :=
  (NFLocal.unit_orders F hO σ hσ).1

theorem card_homology_subCompNormHom_integerUnits_eq_ramificationIdx
    (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E]) (σ : G)
    (hσ : ∀ x : G, x ∈ Subgroup.zpowers σ) :
    Nat.card (Rep.FiniteCyclicGroup.subCompNormHom (integerUnitsRep hO) σ).homology =
      ramificationIdx F E :=
  (NFLocal.unit_orders F hO σ hσ).2

end LocalField
