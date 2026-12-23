/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Analysis.Calculus.TangentCone

section Chapter08Definition823

open Filter

-- Domain sampling:
-- * primary domain: one-sided tangent directions in real normed spaces
-- * inspected mathlib owners:
--   `posTangentConeAt`
--   `tangentConeAt NNReal`
--   `mem_tangentConeAt_iff_exists_seq`
-- * source/core/bridge triage:
--   `source-facing`: the textbook set `SFD(xStar, X)`, represented here only through the
--     sequence-membership bridge below
--   `core/canonical`: `posTangentConeAt X xStar`
--   `bridge/view`: `mem_posTangentConeAt_iff_exists_seq_pos`

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Chapter08 Definition 8.2.3: the source set `SFD(xStar, X)` is realized by the canonical
positive tangent cone `posTangentConeAt X xStar`. -/
#check (posTangentConeAt : Set E → E → Set E)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap08/Definition_8_2_3.lean
Chapter08 Definition 8.2.3 (source-language bridge): sequential feasible directions are exactly
the members of the positive tangent cone. -/
#check (_root_.mem_posTangentConeAt_iff_exists_seq_pos :
    ∀ {X : Set E} {xStar d : E},
    d ∈ posTangentConeAt X xStar ↔
      ∃ dSeq : ℕ → E, ∃ delta : ℕ → ℝ,
        (∀ k, 0 < delta k) ∧
        (∀ k, xStar + delta k • dSeq k ∈ X) ∧
        Tendsto dSeq atTop (nhds d) ∧
        Tendsto delta atTop (nhds (0 : ℝ)))

end Chapter08Definition823
