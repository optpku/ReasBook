/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_2
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_extra_1
import ReasLib.Analysis.SpecialFunctions.DyadicOscillation

noncomputable section

/- The repository does not carry a local `source/` tree for this item. The imported definition retains
the explicit dyadic-shell function from `(14.1.43)`-`(14.1.44)` using the printed source branch on the
positive dyadic shells together with the source symmetry clause on `[-1, 0)`. The accessible book
PDF reproduces that branch together with the later Lipschitz/Clarke/non-extremum claims, but no
authoritative erratum correcting the printed formula was found during statement repair, so this
file records the textbook claims as a proposition about the literal printed branch. -/

/-- sun_yuan_otm_ch14_example_14_1_extra_5_0611
Chapter14 Example 14.1-extra-5: for the explicit dyadic-shell function from `(14.1.43)`-`(14.1.44)`,
the textbook claim package consists of a Lipschitz bound on `[-1, 1]`, the Clarke directional
derivative identities `fᵒ(0; ±1) = 3`, and the assertion that `0` is not a local extremum.
The endpoint jump in the literal printed branch blocks the assertion of this proposition. -/
structure example141Extra5SourceClaim : Prop where
  /-- The textbook package claims a Lipschitz bound on `[-1, 1]`. -/
  lipschitzOnDomain :
    ∃ K : NNReal, LipschitzOnWith K Real.DyadicOscillation.eval Real.DyadicOscillation.domain
  /-- The right Clarke directional derivative at `0` is the printed value `3`. -/
  clarkeDirectionalDeriv_pos :
    clarkeDirectionalDerivReal Real.DyadicOscillation.eval 0 1 = 3
  /-- The left Clarke directional derivative at `0` is the printed value `3`. -/
  clarkeDirectionalDeriv_neg :
    clarkeDirectionalDerivReal Real.DyadicOscillation.eval 0 (-1) = 3
  /-- The textbook package asserts that `0` is not a local extremum. -/
  not_isLocalExtr :
    ¬ IsLocalExtr Real.DyadicOscillation.eval (0 : ℝ)

namespace example141Extra5SourceClaim

/-- Construct the labeled source-claim package from its four textbook clauses. -/
def ofComponents
    (h_lipschitzOnDomain :
      ∃ K : NNReal, LipschitzOnWith K Real.DyadicOscillation.eval Real.DyadicOscillation.domain)
    (h_clarkeDirectionalDeriv_pos :
      clarkeDirectionalDerivReal Real.DyadicOscillation.eval 0 1 = 3)
    (h_clarkeDirectionalDeriv_neg :
      clarkeDirectionalDerivReal Real.DyadicOscillation.eval 0 (-1) = 3)
    (h_not_isLocalExtr :
      ¬ IsLocalExtr Real.DyadicOscillation.eval (0 : ℝ)) :
    example141Extra5SourceClaim :=
  { lipschitzOnDomain := h_lipschitzOnDomain
    clarkeDirectionalDeriv_pos := h_clarkeDirectionalDeriv_pos
    clarkeDirectionalDeriv_neg := h_clarkeDirectionalDeriv_neg
    not_isLocalExtr := h_not_isLocalExtr }

end example141Extra5SourceClaim

/-- Unfolding formula for the labeled source claim package of Chapter14 Example 14.1-extra-5. -/
theorem example141Extra5SourceClaim_iff :
    example141Extra5SourceClaim ↔
      (∃ K : NNReal, LipschitzOnWith K Real.DyadicOscillation.eval Real.DyadicOscillation.domain) ∧
        clarkeDirectionalDerivReal Real.DyadicOscillation.eval 0 1 = 3 ∧
        clarkeDirectionalDerivReal Real.DyadicOscillation.eval 0 (-1) = 3 ∧
        ¬ IsLocalExtr Real.DyadicOscillation.eval (0 : ℝ) := by
  constructor
  · intro h
    exact ⟨h.lipschitzOnDomain, h.clarkeDirectionalDeriv_pos, h.clarkeDirectionalDeriv_neg,
      h.not_isLocalExtr⟩
  · rintro ⟨h_lipschitzOnDomain, h_clarkeDirectionalDeriv_pos, h_clarkeDirectionalDeriv_neg,
      h_not_isLocalExtr⟩
    exact example141Extra5SourceClaim.ofComponents
      h_lipschitzOnDomain
      h_clarkeDirectionalDeriv_pos
      h_clarkeDirectionalDeriv_neg
      h_not_isLocalExtr

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Example_14_1_extra_5.lean
The endpoint jump at `1` in the literal printed branch contradicts the Lipschitz field of
the textbook claim. The first-shell values approach `-11 / 4` from the left, while the
value at `1` is `5 / 2`. -/
#check (_root_.Real.DyadicOscillation.not_lipschitzOn :
  ¬ ∃ K : NNReal, LipschitzOnWith K Real.DyadicOscillation.eval Real.DyadicOscillation.domain)
