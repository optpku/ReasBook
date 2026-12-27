/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_20_NormRelationInvariants
public import NumberFields_Keune_2023.Ch18.Notation_18_19
public import NumberFields_Keune_2023.Ch18.Corollary_18_72_NormCoefficient

/-! # Lemma 18.9 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

namespace NumberField

theorem mul_trivialCoeff_le_invariantSum (G : Type u) [Group G] [Fintype G] [Nontrivial G]
    {A : Type v} [AddCommGroup A] (ρ : Representation ℤ G A) {n : Subgroup G →₀ ℤ}
    (hn : IsNormRelation n) :
    ∀ x : A, n ⊥ • x ∈ invariantSum ρ :=
  smul_invariantSum_of_isNormRelation ρ hn

end NumberField
