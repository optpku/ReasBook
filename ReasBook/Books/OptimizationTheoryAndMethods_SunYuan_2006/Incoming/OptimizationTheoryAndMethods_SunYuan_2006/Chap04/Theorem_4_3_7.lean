/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7

open Filter Topology

-- The finite-window theorem (4.3.42) is at restart indices with n ≤ r.
-- A period-one counterexample for n = 2 is in checks/ShortRestart.lean.
-- The all-index estimate (4.3.43) quoted after the theorem is separate.
section

variable {n : ℕ} {f : ConjugateGradientPoint n → ℝ}
  (method : ConjugateGradientRun (ConjugateGradientPoint n) f) (r : ℕ)

-- S-026-L110
#check @restartedPRP_nStepQuadraticRate
example (h : method.HasRestartRateAssumptions r 1) :
    let z := method.restartRatePoint r h.toHasSourceRestartRateAssumptions
    (fun k : ℕ => method.x (k * r + n) - z) =O[atTop]
      (fun k : ℕ => dist (method.x (k * r)) z ^ 2) :=
  restartedPRP_nStepQuadraticRate f method r h

-- S-026-L120
theorem polakRibierePolyakRestart_nStepSuperquadratic (h : method.HasRestartRateAssumptions r 1) :
    let z := method.restartRatePoint r h.toHasSourceRestartRateAssumptions
    fderiv ℝ (hessianAt f) z = 0 → ∀ A : ℝ, 0 ≤ A →
      (∀ᶠ k in atTop, ‖method.x (k / r * r) - z‖ ^ 2 ≤ A * ‖method.x k - z‖ ^ 2) →
      (fun k : ℕ => method.x (k + n) - z) =o[atTop]
        (fun k : ℕ => dist (method.x k) z ^ 2) :=
  method.superquadraticRate_of_flatHessian (by norm_num) r h

-- S-026-L145
#check @fletcherReevesRestart_nStepQuadraticRate
example (h : method.HasRestartRateAssumptions r 0) :
    let z := method.restartRatePoint r h.toHasSourceRestartRateAssumptions
    (fun k : ℕ => method.x (k * r + n) - z) =O[atTop]
      (fun k : ℕ => dist (method.x (k * r)) z ^ 2) :=
  fletcherReevesRestart_nStepQuadraticRate f method r h

-- S-026-L155
theorem fletcherReevesRestart_nStepSuperquadratic (h : method.HasRestartRateAssumptions r 0) :
    let z := method.restartRatePoint r h.toHasSourceRestartRateAssumptions
    fderiv ℝ (hessianAt f) z = 0 → ∀ A : ℝ, 0 ≤ A →
      (∀ᶠ k in atTop, ‖method.x (k / r * r) - z‖ ^ 2 ≤ A * ‖method.x k - z‖ ^ 2) →
      (fun k : ℕ => method.x (k + n) - z) =o[atTop]
        (fun k : ℕ => dist (method.x k) z ^ 2) :=
  method.superquadraticRate_of_flatHessian (by norm_num) r h

end
