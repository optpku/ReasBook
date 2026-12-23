/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_8_extra_2
import Mathlib.Tactic.Recall

open Filter Topology

-- S-112-L113
-- The generalized Jacobian and the secants have a common limit in finite dimensions.
recall _root_.SemismoothAt.existsCommonLimitFinite
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (hf : SemismoothAt f x) (u : E) :
    ∃ w, hasSemismoothLinearizationLimit f x u w ∧
      Tendsto (semismoothDifferenceQuotient f x) (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 w)
