/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import ReasLib.Optimization.Problems.CubicProgram
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Problems 2.11 and 2.17 (Hock–Schittkowski 86 and 117)

The last five rows of the constraint matrix appear with the dual problem
on p. 647. One pair of feasible points bounds both global values.
-/

noncomputable section

namespace SunYuan.TestFunctions

open CubicProgram

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

namespace Cubics

def C : Fin 5 → Fin 5 → ℝ :=
  ![![30,-20,-10,32,-10],![-20,39,-6,-31,32],![-10,-6,10,-6,-10],
    ![32,-31,-6,39,-20],![-10,32,-10,-20,30]]
def d : Fin 5 → ℝ := ![4,8,10,6,2]
def e : Fin 5 → ℝ := ![-15,-27,-36,-18,-12]
def A : Fin 10 → Fin 5 → ℝ :=
  ![![-16,2,0,1,0],![0,-2,0,4,2],![-3.5,0,2,0,0],![0,-2,0,-4,-1],![0,-9,-2,1,-2.8],
    ![2,0,-4,0,0],![-1,-1,-1,-1,-1],![-1,-2,-3,-2,-1],![1,2,3,4,5],![1,1,1,1,1]]
def b : Fin 10 → ℝ := ![-40,-2,-0.25,-4,-4,-1,-40,-60,5,1]

def pack (y : Fin 10 → ℝ) (z : Fin 5 → ℝ) : X 15 := WithLp.toLp 2 (Fin.append y z)
def left (x : X 15) (i : Fin 10) := x (i.castAdd 5)
def right (x : X 15) (i : Fin 5) := x (i.natAdd 10)

@[simp] theorem left_pack (y z) : left (pack y z) = y := funext (Fin.append_left y z)
@[simp] theorem right_pack (y z) : right (pack y z) = z := funext (Fin.append_right y z)

theorem symm (i j) : C i j = C j i := by fin_cases i <;> fin_cases j <;> rfl
theorem pos (i) : 0 ≤ d i := by fin_cases i <;> norm_num [d, Matrix.cons_val]

set_option maxHeartbeats 600000 in
theorem semidefinite (v : Fin 5 → ℝ) : 0 ≤ form C v v := by
  norm_num [form,C,Fin.sum_univ_succ,Matrix.cons_val]
  rw [show (2 : Fin 3).succ = 3 by rfl, show (3 : Fin 4).succ = 4 by rfl,
    show (2 : Fin 4).succ = 3 by rfl]
  linarith only [sq_nonneg (30*v 0 - 20*v 1 - 10*v 2 + 32*v 3 - 10*v 4),
    sq_nonneg (77*v 1 - 38*v 2 - 29*v 3 + 76*v 4),
    sq_nonneg (32*v 2 - 8*v 3 - 64*v 4),sq_nonneg (v 3)]

def x₀ : X 5 := !₂[0.3,0.33346760653461,0.4,0.4283101047818,0.22396487356080]
def yz₀ := pack
  ![0,0,5.17404072769817,0,3.06110868775845,11.83954566480073,0.0000000000002,0,0.10389619077062,0]
  ![0.3,0.33346760653461,0.4,0.4283101047817,0.22396487356080]

end Cubics

open Cubics

def p211 : Problem 5 :=
  ⟨fun x => primal C d e x, {x | Feasible A b x}, !₂[0,0,0,0,1],
    !₂[0.3,0.33346761,0.4,0.42831010,0.22396487]⟩

def p217 : Problem 15 :=
  ⟨fun x => dual C d b (left x) (right x),
   {x | DualFeasible A C d e (left x) (right x)},
   pack ![0.001,0.001,0.001,0.001,0.001,0.001,60,0.001,0.001,0.001]
     ![0.001,0.001,0.001,0.001,0.001],
   pack ![0,0,5.174136,0,3.061093,11.83968,0,0,0.1039071,0]
     ![0.2999929,0.3334709,0.3999910,0.4283145,0.2239607]⟩

theorem p211_p217_weak_duality {x y} (hx : x ∈ p211.feasible) (hy : y ∈ p217.feasible) :
    0 ≤ p211.f x + p217.f y :=
  weak_duality Cubics.symm semidefinite pos hx hy

set_option maxHeartbeats 1200000

theorem p211_start : p211.f p211.start = 20 := by
  norm_num [p211,primal,C,d,e,form,Fin.sum_univ_succ,Matrix.cons_val]

theorem p217_start : p217.f p217.start = 2400.10530006 := by
  norm_num [p217,dual,C,d,b,form,Fin.sum_univ_succ,Matrix.cons_val]

theorem p211_reported : p211.reported ∉ p211.feasible := by
  intro h
  have h' := h.2 4
  norm_num [p211,A,b,Fin.sum_univ_succ,Matrix.cons_val] at h'

theorem p217_reported : p217.reported ∉ p217.feasible := by
  intro h
  have h' := h.2.2 0
  norm_num [p217,A,C,d,e,Fin.sum_univ_succ,Matrix.cons_val] at h'

theorem p211_upper : x₀ ∈ p211.feasible ∧ p211.f x₀ ≤ -32.34867896572 := by
  norm_num [p211,primal,Feasible,x₀,A,b,C,d,e,form,Fin.sum_univ_succ,Fin.forall_iff_succ,
    Matrix.cons_val]

theorem p217_upper : yz₀ ∈ p217.feasible ∧ p217.f yz₀ ≤ 32.34867896574 := by
  norm_num [p217,dual,DualFeasible,yz₀,A,b,C,d,e,form,Fin.sum_univ_succ,Fin.forall_iff_succ,
    Matrix.cons_val]

theorem p211_bracket : p211.Bracket (-32.34867896574) (-32.34867896572) := by
  refine ⟨fun x hx => ?_, x₀, p211_upper⟩
  linarith only [p211_p217_weak_duality hx p217_upper.1,p217_upper.2]

theorem p217_bracket : p217.Bracket 32.34867896572 32.34867896574 := by
  refine ⟨fun x hx => ?_, yz₀, p217_upper⟩
  linarith only [p211_p217_weak_duality p211_upper.1 hx,p211_upper.2]

end SunYuan.TestFunctions
