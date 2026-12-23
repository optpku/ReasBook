/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_3
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_3.Bounded
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_3.TwoMinima

-- Without convexity the sublevel may consist of two distinct global minima.
#check @SunYuan.TwoMinima.counterexample

open Filter
noncomputable section
section
variable {n : ℕ}
local notation "Point" => ConjugateGradientPoint n

-- S-022-L40
theorem PolakRibierePolyakConjugateGradientMethod.converges_of_convexLevel (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (hStationaryUpdate : ∀ k : ℕ, method.g k = 0 → method.x (k + 1) = method.x k)
    (hv : Convex ℝ (lowerLevelSetOn Set.univ f method.x0))
    (hLevelHessian : ∃ m > 0, HasLowerLevelHessianLowerBound Set.univ f method.x0 m) :
    ∃ xStar : Point,
      IsMinOn f Set.univ xStar ∧
        Tendsto method.x atTop (nhds xStar) ∧
        ∀ y : Point, IsMinOn f Set.univ y → y = xStar := by
  obtain ⟨m,hm,hl⟩ := hLevelHessian
  obtain ⟨z,hz,hu,ht⟩ := polakRibierePolyakConjugateGradient_tendsto_uniqueGlobalMinimizer
    f hC2 method hStationaryUpdate hv (method.boundedLevel hC2 hv hm hl) m hm hl
  exact ⟨z,hz,ht,hu⟩

end
end
