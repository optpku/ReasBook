/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib
import ReasLib.Analysis.Convex.SupportFunction

-- Domain sampling for this file:
-- * primary domain: support functions of subsets of real normed spaces, formed from the
--   continuous-dual pairing;
-- * sampled core declarations: `EReal`, `sSup_empty`, and `le_sSup` give the canonical
--   complete-lattice API for taking suprema while retaining the empty-set value;
-- * sampled project precedent: `Chapter01/Definition_1_3_extra_3.lean` keeps a source-facing
--   owner as a thin bridge to canonical upstream structure rather than introducing a wrapper;
-- * the continuous-dual support function is the `sSup` of the `EReal`-valued image
--   of the dual pairing.

universe u

section Chapter14Definition141Extra3

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Definition_14_1_extra_3.lean
Chapter14 Definition 14.1-extra-3 gives the support function on the continuous dual.
-/
#check (_root_.SupportFunction.support_function_continuous : Set X → (X →L[ℝ] ℝ) → EReal)

#check (_root_.SupportFunction.support_function_continuous_apply :
  ∀ (Ω : Set X) (ξ : X →L[ℝ] ℝ),
    SupportFunction.support_function_continuous Ω ξ = sSup ((fun x : X ↦ (ξ x : EReal)) '' Ω))

#check (_root_.SupportFunction.support_function_continuous_empty :
  ∀ (ξ : X →L[ℝ] ℝ), SupportFunction.support_function_continuous (∅ : Set X) ξ = ⊥)

#check (_root_.SupportFunction.le_support_function_continuous_of_mem :
  ∀ {Ω : Set X} (ξ : X →L[ℝ] ℝ) {x : X}, x ∈ Ω →
    (ξ x : EReal) ≤ SupportFunction.support_function_continuous Ω ξ)

end Chapter14Definition141Extra3
