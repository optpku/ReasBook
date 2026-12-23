/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

import Mathlib
import ReasLib.Analysis.Convex.InnerPolarCone

universe u

open scoped InnerProductSpace Pointwise Set

/- ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017:Chap06/Definition_6_22.lean
Definition 6.22 (1): the polar cone `Cᵒ⊖` of `C` consists of the vectors `u` such that the
inner-product supremum of `C` at `u` is nonpositive.
-/
#check (_root_.Set.polarCone :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗], Set 𝓗 → Set 𝓗)

#check (_root_.Set.mem_polarCone_iff :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
      {C : Set 𝓗} {u : 𝓗},
      u ∈ Cᵒ⊖ ↔ sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 0)

#check (_root_.Set.mem_polarCone_iff_forall_inner_nonpos :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
      {C : Set 𝓗} {u : 𝓗},
      u ∈ Cᵒ⊖ ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 0)

#check (_root_.ProperCone.mem_innerDual_neg_iff :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
      {C : Set 𝓗} {u : 𝓗},
      u ∈ (ProperCone.innerDual (-C) : Set 𝓗) ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 0)

#check (_root_.Set.polarCone_eq_innerDual_neg :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
      (C : Set 𝓗), Cᵒ⊖ = (ProperCone.innerDual (-C) : Set 𝓗))

/- Definition 6.22 (2): the dual cone `Cᵒ⊕` is the negative of the polar cone. -/
#check (_root_.Set.dualCone :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗], Set 𝓗 → Set 𝓗)

#check (_root_.Set.mem_dualCone_iff :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
      {C : Set 𝓗} {u : 𝓗}, u ∈ Cᵒ⊕ ↔ -u ∈ Cᵒ⊖)

#check (_root_.ProperCone.neg_mem_innerDual_neg_iff :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
      {C : Set 𝓗} {u : 𝓗},
      -u ∈ (ProperCone.innerDual (-C) : Set 𝓗) ↔ u ∈ (ProperCone.innerDual C : Set 𝓗))

#check (_root_.Set.dualCone_eq_innerDual :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
      (C : Set 𝓗), Cᵒ⊕ = (ProperCone.innerDual C : Set 𝓗))

/- Definition 6.22 (3): a set is self-dual when it coincides with its dual cone. -/
#check (_root_.Set.IsSelfDual :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗], Set 𝓗 → Prop)

#check (_root_.Set.isSelfDual_iff :
    ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
      {C : Set 𝓗}, C.IsSelfDual ↔ C = Cᵒ⊕)
