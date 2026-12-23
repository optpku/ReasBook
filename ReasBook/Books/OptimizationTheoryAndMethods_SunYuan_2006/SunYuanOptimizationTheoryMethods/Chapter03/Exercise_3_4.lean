/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import SunYuanOptimizationTheoryMethods.Computations.Endpoints
import ReasLib.Optimization.Problems.Rosenbrock.Newton
import ReasLib.Optimization.Problems.Rosenbrock.Steepest

noncomputable section

-- Domain sampling:
-- * `IsMinOn` is the canonical mathlib owner for minimizers.
-- * `extendedRosenbrockFunction` in Chapter 4 and the constrained Rosenbrock data in Chapter 12
--   are downstream views of the same benchmark family.
-- Source/core/bridge triage:
-- * source-facing: the standard Rosenbrock benchmark on `ℝ²` and its named points.
-- * core/canonical: the shared carrier `rosenbrockPoint` and objective `rosenbrockFunction`.
-- * bridge/view: later extended or constrained Rosenbrock variants.

#check @_root_.rosenbrockPoint

#check @_root_.rosenbrockFunction

#check @_root_.rosenbrockInitialPoint

#check @_root_.rosenbrockMinimizer

#check @_root_.rosenbrockFunction_nonneg

#check @_root_.rosenbrockMinimizer_apply_zero

#check @_root_.rosenbrockMinimizer_apply_one

/-- Helper for Chapter03 Exercise 3.4: evaluating the Rosenbrock objective at `(1, 1)` gives `0`. -/
lemma rosenbrockFunction_eq_zero_atMinimizer :
    rosenbrockFunction rosenbrockMinimizer = 0 := by
  -- Rewrite the coordinates of the reference minimizer before normalizing the arithmetic.
  rw [rosenbrockFunction, rosenbrockMinimizer_apply_zero, rosenbrockMinimizer_apply_one]
  norm_num

#check @_root_.rosenbrockFunction_isMinOn

#check @_root_.rosenbrockFunction_minimizer_eq_zero

namespace SunYuan.RosenbrockRuns

open Rosenbrock Filter Topology

theorem steepest {v : ℕ → rosenbrockPoint} {α : ℕ → ℝ}
    (h₀ : v 0 = rosenbrockInitialPoint)
    (ha : ∀ k, Steepest.Exact (v k) (α k))
    (hv : ∀ k, v (k+1) = Steepest.trial (v k) (α k)) :
    (∀ k, rosenbrockFunction (v k) ≤ (14599999/14600000)^k * rosenbrockFunction (v 0)) ∧
    Tendsto v atTop (𝓝 rosenbrockMinimizer) := by
  apply Steepest.rate (h₀.symm ▸ Steepest.initial)
  intro k
  rw [hv k]
  exact (ha k).2 (show (0.00001:ℝ) ∈ Set.Ici 0 by norm_num)

theorem fixed_step {v : ℕ → rosenbrockPoint}
    (h₀ : v 0 = rosenbrockInitialPoint)
    (hv : ∀ k, v (k+1) = Steepest.trial (v k) 0.00001) :
    Tendsto v atTop (𝓝 rosenbrockMinimizer) :=
  (Steepest.rate (v := v) (by rw [h₀]; exact Steepest.initial)
    (fun k => le_of_eq (congrArg rosenbrockFunction (hv k)))).2

def trajectory := Newton.iterate rosenbrockInitialPoint

theorem newton :
    (∀ k z, fderiv ℝ (gradient rosenbrockFunction) (trajectory k) (z-trajectory k) =
      -gradient rosenbrockFunction (trajectory k) ↔ z = trajectory (k+1)) ∧
    Tendsto trajectory atTop (𝓝 rosenbrockMinimizer) :=
  Newton.run (by norm_num [Rosenbrock.residual,rosenbrockInitialPoint])

def coordinates (k : ℕ) := (1 - trajectory k 0, Rosenbrock.residual (trajectory k))

def update (p : ℝ × ℝ) :=
  let t := p.1/(1+200*p.2)
  (p.1-t,t^2)

theorem coordinates_zero : coordinates 0 = (2.2,0.44) := by
  norm_num [coordinates,trajectory,Newton.iterate,Rosenbrock.residual,rosenbrockInitialPoint]

theorem coordinates_succ (k : ℕ) : coordinates (k+1) = update (coordinates k) := by
  change (1 - Newton.step (trajectory k) 0, Rosenbrock.residual (Newton.step (trajectory k))) = _
  rw [Newton.residual_step]
  simp [Newton.step,update,Newton.motion,coordinates,sub_add_eq_sub_sub]

theorem exact_value (k : ℕ) : rosenbrockFunction (trajectory k) =
    100*(coordinates k).2^2 + (coordinates k).1^2 := value _

theorem early_rise : 1400 < rosenbrockFunction (trajectory 2) := by
  rw [exact_value,coordinates_succ,coordinates_succ,coordinates_zero]
  norm_num [update]

set_option maxHeartbeats 1300000 in
theorem newton_six : rosenbrockFunction (trajectory 6) ≤ 1/10^19 := by
  rw [exact_value,coordinates_succ,coordinates_succ,coordinates_succ,
    coordinates_succ,coordinates_succ,coordinates_succ,coordinates_zero]
  norm_num [update]

end SunYuan.RosenbrockRuns

namespace SunYuan.TestFunctions.Runs

/-- Endpoint accuracy for the numerical runs of Exercise 3.4.
The method, stopping test and trial steps are recorded by tools/benchmark.py. -/
theorem exercise_3_4_endpoints :
    Near p11 sd_p11_2 ∧
    Near p11 newton_p11_2 :=
  ⟨sd_p11_2_near,
   newton_p11_2_near⟩

end SunYuan.TestFunctions.Runs
