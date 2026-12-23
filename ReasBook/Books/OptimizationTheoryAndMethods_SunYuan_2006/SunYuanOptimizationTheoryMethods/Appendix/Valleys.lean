/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import ReasLib.Optimization.Problems.Rosenbrock.Chain
import ReasLib.Optimization.Problems.PowellSingular.Minimum
import ReasLib.Optimization.Problems.Wood

/-!
# Appendix Problems 1.1–1.5 and 2.7

The extended objective sums all consecutive pairs. The bounded Wood
problem and its unconstrained counterpart use a single objective.
-/

noncomputable section

namespace SunYuan.TestFunctions

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def p11 : Problem 2 := unconstrained rosenbrockFunction rosenbrockInitialPoint rosenbrockMinimizer

theorem p11_optimal : p11.Optimal 0 :=
  ⟨Set.mem_univ _, rosenbrockFunction_minimizer_eq_zero, rosenbrockFunction_isMinOn⟩

theorem p11_start : p11.f p11.start = 24.2 := by
  change rosenbrockFunction rosenbrockInitialPoint = _
  norm_num [rosenbrockFunction, rosenbrockInitialPoint]

/-- The parameter counts links. The displayed alternating start ends in 1
when the number of coordinates is even. -/
def p12 (links : ℕ) : Problem (links+1) :=
  unconstrained (Rosenbrock.chain links)
    (WithLp.toLp 2 fun i : Fin (links+1) => if i.val % 2 = 0 then -1.2 else 1)
    (Rosenbrock.ones _)

theorem p12_optimal (n : ℕ) : (p12 n).Optimal 0 :=
  ⟨Set.mem_univ _, Rosenbrock.chain_ones _, Rosenbrock.chain_isMinOn _⟩

theorem p12_unique {n : ℕ} (hn : 0 < n) (x : X (n+1)) :
    IsMinOn (p12 n).f (p12 n).feasible x ↔ x = (p12 n).reported :=
  Rosenbrock.chain_minimizer_iff hn _

theorem p12_first_link : (p12 1).start = p11.start ∧ (p12 1).f = p11.f := by
  constructor
  · change (p12 1).start = rosenbrockInitialPoint
    ext i
    fin_cases i <;> norm_num [p12, unconstrained, rosenbrockInitialPoint]
  · funext x
    change Rosenbrock.chain 1 x = rosenbrockFunction x
    rw [Rosenbrock.chain, Fintype.sum_unique]
    rfl

theorem p12_start (k : ℕ) : (p12 (2*k+1)).f (p12 (2*k+1)).start = 24.2+508.2*(k:ℝ) := by
  let a (j : ℕ) : ℝ := if j%2 = 0 then -1.2 else 1
  have h (n : ℕ) : (p12 n).f (p12 n).start =
      ∑ i : Fin n, Rosenbrock.link (a i.val) (a (i.val+1)) := rfl
  rw [h]
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,Fintype.sum_unique]
    norm_num [a,Rosenbrock.link]
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last,ih]
    have h₁ : a (2*k+1) = 1 := if_neg (by omega)
    have h₂ : a (2*k+1+1) = -1.2 := if_pos (by omega)
    have h₃ : a (2*k+1+1+1) = 1 := if_neg (by omega)
    rw [h₁,h₂,h₃]
    norm_num [Rosenbrock.link]
    ring

def p13 : Problem 4 := unconstrained Wood.objective !₂[-3,-1,-3,-1] (fill _ 1)

theorem p13_optimal : p13.Optimal 0 :=
  p13.optimal_of_lower (Set.mem_univ _) ((Wood.zero_iff _).mpr ⟨rfl,rfl,rfl,rfl⟩)
    (fun x _ => Wood.nonneg x)

theorem p13_start : p13.f p13.start = 19192 := by
  norm_num [p13,unconstrained,Wood.objective]

def p14 : Problem 4 := unconstrained powellSingularFunction !₂[3,-1,0,1] 0

theorem p14_optimal : p14.Optimal 0 :=
  ⟨Set.mem_univ _, (PowellSingular.zero_iff 0).mpr rfl, (PowellSingular.minimizer_iff _).mpr rfl⟩

theorem p14_start : p14.f p14.start = 215 := by
  norm_num [p14, unconstrained, powellSingularFunction]

def p15 : Problem 2 :=
  unconstrained (fun x => 100 * (x 1 - x 0^3)^2 + (1 - x 0)^2) !₂[-1.2,-1] (fill _ 1)

theorem p15_optimal : p15.Optimal 0 := by
  refine p15.optimal_of_lower (Set.mem_univ _) ?_ ?_
  · norm_num [p15, unconstrained]
  intro x _
  simp only [p15, unconstrained]
  positivity

theorem p15_start : p15.f p15.start = 57.8384 := by norm_num [p15, unconstrained]

def p27 : Problem 4 := { p13 with feasible := box 4 (-10) 10 }

theorem p27_optimal : p27.Optimal 0 :=
  ⟨fill_mem_box (by norm_num) (by norm_num), p13_optimal.2.1,
    fun y _ => p13_optimal.2.2 (Set.mem_univ y)⟩

theorem p27_start : p27.f p27.start = 19192 := p13_start

end SunYuan.TestFunctions
