/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.InteriorPoint.CentralPath

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Definition_9_7_extra_2.lean
Chapter09 Definition 9.7-extra-2. The central path `𝒞` attached to the residual map `F`
consists of the triples `(x_τ, y_τ, λ_τ)` for which some `τ > 0` satisfies
`F (x_τ, y_τ, λ_τ) = (0, 0, τ e)` and both `y_τ` and `λ_τ` are coordinatewise strictly positive.
-/
#check (_root_.PrimalDual.residualCentralPath :
  ∀ {n m : ℕ},
    (PrimalDual.CentralPathState n m → PrimalDual.CentralPathState n m) →
      Set (PrimalDual.CentralPathState n m))

#check (_root_.PrimalDual.mem_residualCentralPath_iff_exists_target_eq :
  ∀ {n m : ℕ} (F : PrimalDual.CentralPathState n m → PrimalDual.CentralPathState n m)
    (point : PrimalDual.CentralPathState n m),
    point ∈ PrimalDual.residualCentralPath F ↔
      ∃ τ > 0,
        F point = PrimalDual.CentralPathState.tauTarget τ ∧
          EuclideanSpace.IsStrictlyPositive point.y ∧
          EuclideanSpace.IsStrictlyPositive point.lam)
