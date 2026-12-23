/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import ReasLib.Analysis.Convergence.QStep
import ReasLib.Analysis.Convergence.QStepExamples

open Filter

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_5_2.lean
Chapter01 Theorem 1.5.2 (1): if a sequence converges `Q`-superlinearly to `xStar` and the
current errors are nonzero on a tail, then the normalized step lengths
`‖x (k + 1) - x k‖ / ‖x k - xStar‖` tend to `1`.
-/
#check (_root_.QConvergence.stepRatio_tendsto_one :
  ∀ {E : Type u}
    [NormedAddCommGroup E] (x : ℕ → E) (xStar : E)
    (hq : HasQSuperlinearConvergenceTo x xStar)
    (hne : ∀ᶠ k in atTop, x k ≠ xStar),
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k - xStar‖) atTop (nhds 1))

/- Chapter01 Theorem 1.5.2 (2): in general, the converse of `(1)` is false; there exists a real
sequence whose normalized step lengths tend to `1` but which does not converge
`Q`-superlinearly to `0`.
-/
#check (_root_.QConvergence.exists_stepRatio_one_not_qSuperlinear :
  ∃ x : ℕ → ℝ,
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k‖) atTop (nhds 1) ∧
        ¬ HasQSuperlinearConvergenceTo x 0)

#check (_root_.QConvergence.alternatingFactorial : ℕ → ℝ)

#check (_root_.QConvergence.alternatingFactorial_succ :
  ∀ (n : ℕ),
    (_root_.QConvergence.alternatingFactorial (n + 1) =
      let i := n / 2 + 1
      if n % 2 = 0 then 1 / (Nat.factorial i : ℝ) else 2 / (Nat.factorial i : ℝ)))

#check (_root_.QConvergence.abs_stepRatio_sub_one_le_qErrorRatio :
  ∀ {E : Type u} [NormedAddCommGroup E] {x : ℕ → E} {xStar : E} {k : ℕ}
    (hk : x k ≠ xStar),
    |‖x (k + 1) - x k‖ / ‖x k - xStar‖ - 1| ≤ qErrorRatio x xStar 1 k)

#check (_root_.QConvergence.alternatingFactorial_pair :
  ∀ (n : ℕ),
    _root_.QConvergence.alternatingFactorial (2 * n + 1) =
        1 / (Nat.factorial (n + 1) : ℝ) ∧
      _root_.QConvergence.alternatingFactorial (2 * n + 2) =
        2 / (Nat.factorial (n + 1) : ℝ))

#check (_root_.QConvergence.alternatingFactorial_stepRatio_bound :
  ∀ (k : ℕ),
    |‖_root_.QConvergence.alternatingFactorial (k + 1) - _root_.QConvergence.alternatingFactorial k‖ /
        ‖_root_.QConvergence.alternatingFactorial k‖ - 1| ≤
      1 / (k + 1 : ℝ))

#check (_root_.QConvergence.alternatingFactorial_qErrorRatio_odd :
  ∀ (n : ℕ),
    qErrorRatio _root_.QConvergence.alternatingFactorial 0 1 (2 * n + 1) = 2)

#check (_root_.QConvergence.stepRatio_tendsto_one_restricted :
  ∀ {E : Type u}
    [NormedAddCommGroup E] (x : ℕ → E) (xStar : E)
    (hq : HasQSuperlinearConvergenceTo x xStar),
    Tendsto
      (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k - xStar‖)
      (atTop ⊓ principal {k | x k ≠ xStar})
      (nhds 1))

#check (_root_.QConvergence.alternatingFactorial_stepRatio_tendsto_one :
  Tendsto
      (fun k ↦
        ‖_root_.QConvergence.alternatingFactorial (k + 1) - _root_.QConvergence.alternatingFactorial k‖ /
          ‖_root_.QConvergence.alternatingFactorial k‖)
      atTop (nhds 1))

#check (_root_.QConvergence.alternatingFactorial_not_qSuperlinear_zero :
  ¬ HasQSuperlinearConvergenceTo _root_.QConvergence.alternatingFactorial 0)
