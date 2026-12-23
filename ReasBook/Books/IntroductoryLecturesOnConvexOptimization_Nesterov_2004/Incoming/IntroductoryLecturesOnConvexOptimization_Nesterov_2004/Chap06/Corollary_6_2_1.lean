/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.SwitchingParameters

open ReasLib.Optimization.Duality

section

universe u

variable {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Corollary_6_2_1.lean
Corollary 6.2.1: for a fixed index `k`, if
`λ₁,k λ₂,k = α_k α_{k-1}` and `τ_k = 1 - α_{k+1} / α_{k-1}` with
`α_{k-1}, α_{k+1} > 0`, then the step-size condition
`τ_k^2 / (1 - τ_k) ≤ λ_{1,k} λ_{2,k}` is equivalent to
`(α_{k+1} - α_{k-1})^2 ≤ α_{k+1} α_k α_{k-1}^2`.

Rewrite `1 - τ k` as the ratio of the values of `α` at integer indices
`(k : ℤ) + 1` and `(k : ℤ) - 1`. Both values are positive, so clearing
the denominator reduces the bound to the three-term equivalence in Theorem 6.5.
-/
#check (_root_.ReasLib.Optimization.Duality.switchingStepSize_sq_div_le_iff :
  ∀ (α : Set.Ici (-1 : ℤ) → 𝕜) (lambda₁ lambda₂ τ : ℕ → 𝕜) (k : ℕ),
    0 < α (switchingParameters.predIndex k) →
    0 < α (switchingParameters.succIndex k) →
    lambda₁ k * lambda₂ k =
      α (switchingParameters.currentIndex k) * α (switchingParameters.predIndex k) →
    τ k = 1 - α (switchingParameters.succIndex k) / α (switchingParameters.predIndex k) →
    (τ k ^ (2 : ℕ) / (1 - τ k) ≤ lambda₁ k * lambda₂ k ↔
      (α (switchingParameters.succIndex k) - α (switchingParameters.predIndex k)) ^ (2 : ℕ) ≤
        α (switchingParameters.succIndex k) * α (switchingParameters.currentIndex k) *
          (α (switchingParameters.predIndex k)) ^ (2 : ℕ)))

end
