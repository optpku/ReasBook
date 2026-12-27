/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Main
public import NumberFields_Keune_2023.Ch12.Proposition_12_32_Herbrand
public import NumberFields_Keune_2023.Ch12.Remark_12_45_IntegerUnits
public import Mathlib.Algebra.Ring.Subring.Pointwise
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.NumberTheory.LocalField.Basic

/-! # Proposition 12.21 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise
open scoped ValuativeRel

universe u v

namespace LocalField

variable {E : Type u} {F : Type v} {G : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field F] [Algebra F E] [CommGroup G] [Fintype G]
  [MulSemiringAction G E] [IsGaloisGroup G F E]

include F in

theorem herbrandQuotient_integerUnits_eq_one
    (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E]) (σ : G)
    (hσ : ∀ x : G, x ∈ Subgroup.zpowers σ) :
    Rep.FiniteCyclicGroup.herbrandQuotient (integerUnitsRep hO) σ = 1 :=
  NFLocal.small F hO σ hσ

end LocalField
