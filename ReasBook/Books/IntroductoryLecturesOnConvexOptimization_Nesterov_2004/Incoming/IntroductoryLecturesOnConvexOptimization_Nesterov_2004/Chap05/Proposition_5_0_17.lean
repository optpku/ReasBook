/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_21
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance.Remainder

open scoped Gradient HessianLocalNorm SelfConcordantAuxiliaryFunction

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_0_17.lean
Proposition 5.0.17. Apply the lower remainder bound on a short reverse ray and compare
the quadratic and cubic Taylor coefficients at its endpoint. -/
#check (ConvexAnalysis.thirdDirectionalDerivative_le_of_global_remainder_lower_bound :
    ∀ {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hopen : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hMf : 0 < Mf)
    (hremainder :
      ∀ ⦃x y : E⦄ (_ : x ∈ dom) (_ : y ∈ dom),
        (1 / (Mf : ℝ) ^ (2 : ℕ)) *
            ω (selfConcordantOmegaArg Mf ‖y - x‖[f; x]
              (neg_one_lt_mf_mul_of_nonneg
                (hessianLocalNorm_nonneg f x (y - x)))) ≤
          f y - f x - inner ℝ (∇ f x) (y - x))
    (x u : E) (hx : x ∈ dom),
    thirdDirectionalDerivative f x u ≤
      2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ))

#check (ConvexAnalysis.thirdDirectionalDerivative_abs_le_of_global_remainder_lower_bound :
    ∀ {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hopen : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hMf : 0 < Mf)
    (hremainder :
      ∀ ⦃x y : E⦄ (_ : x ∈ dom) (_ : y ∈ dom),
        (1 / (Mf : ℝ) ^ (2 : ℕ)) *
            ω (selfConcordantOmegaArg Mf ‖y - x‖[f; x]
              (neg_one_lt_mf_mul_of_nonneg
                (hessianLocalNorm_nonneg f x (y - x)))) ≤
          f y - f x - inner ℝ (∇ f x) (y - x))
    (x u : E) (hx : x ∈ dom),
    |thirdDirectionalDerivative f x u| ≤
      2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ))

namespace IsSelfConcordantOnWith

/-- If the global lower Taylor remainder bound from
`Theorem_5_1_8.taylor_lower_bound_of_hessian_loewner_lower` holds on an open domain with convex
underlying set for a `C³` function with positive parameter `M_f`, then the function is
self-concordant on that domain with constant `M_f`. This is the canonical owner-level bridge from
Proposition 5.0.17 to `IsSelfConcordantOnWith`. -/
theorem of_global_remainder_lower_bound
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hopen : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hdom : Convex ℝ dom)
    (hMf : 0 < Mf)
    (hremainder :
      ∀ ⦃x y : E⦄ (_ : x ∈ dom) (_ : y ∈ dom),
        (1 / (Mf : ℝ) ^ (2 : ℕ)) *
            ω (selfConcordantOmegaArg Mf ‖y - x‖[f; x]
              (neg_one_lt_mf_mul_of_nonneg
                (hessianLocalNorm_nonneg f x (y - x)))) ≤
          f y - f x - inner ℝ (∇ f x) (y - x)) :
    IsSelfConcordantOnWith dom Mf f :=
  iff_canonical.mpr (ConvexAnalysis.IsSelfConcordantOnWith.of_global_remainder_lower_bound
    hopen hcont hdom hMf hremainder)

end IsSelfConcordantOnWith

end
