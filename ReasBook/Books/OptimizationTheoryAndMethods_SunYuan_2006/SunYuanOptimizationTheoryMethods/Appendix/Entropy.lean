/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.EntropyBounds
import ReasLib.Optimization.Problems.EntropyProgram

/-!
# Global bounds for Problems 2.15 and 2.16 (Hock–Schittkowski 111 and 112)

With right-hand side zero in the third equality, the printed Problem 2.16
is infeasible. The separate revision takes the right-hand side from 2.15.
The two domains are kept distinct, even after exponentiating the variables.
-/

noncomputable section

namespace SunYuan.TestFunctions

open Real EntropyProgram

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  val_five val_six val_seven val_eight val_nine

namespace Entropy

abbrev Vec := Fin 10 → ℝ

def c : Vec :=
  ![-6.089,-17.164,-34.054,-5.914,-24.721,-14.986,-24.100,-10.708,-26.662,-22.179]

def balance (rhs : ℝ) (v : Vec) : Prop :=
  v 0+2*v 1+2*v 2+v 5+v 9 = 2 ∧ v 3+2*v 4+v 5+v 6 = 1 ∧
    v 2+v 6+v 7+2*v 8+v 9 = rhs

def z : Vec :=
  let a : ℝ := -9.78505500853
  let b : ℝ := -12.968920691637
  let t : ℝ := -15.22206015067
  ![a,2*a,2*a+t,b,2*b,a+b,b+t,t,2*t,a+t]

def witness : Vec :=
  ![0.040668087355696,0.147730354340823,0.78315335400923,0.001414219809032,0.485246648699272,
    0.000693172078421,0.027399310714003,0.017947279584930,0.03731436591303,0.096871323865777]

def lo : Vec :=
  ![0.024821253210205,0.090165354958923,0.477987753204493,0.000863151189475,0.29616416015407,
    0.000423068818707,0.016722823059489,0.010953895301625,0.022774351707374,0.059124188394922]
def hi : Vec :=
  ![0.02482125321021,0.090165354958928,0.477987753204498,0.00086315118948,0.296164160154075,
    0.000423068818712,0.016722823059494,0.01095389530163,0.022774351707379,0.059124188394927]

theorem bounds (i) : exp (z i-c i) ∈ Set.Icc (lo i) (hi i) := by
  fin_cases i
  · have h := q0
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q1
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q2
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q3
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q4
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q5
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q6
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q7
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q8
    norm_num [z,c,lo,hi] at h ⊢
    exact h
  · have h := q9
    norm_num [z,c,lo,hi] at h ⊢
    exact h

theorem sum10 (v : Vec) : (∑ i, v i) = (v 0 + (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + (v 6 + (v 7 + (v 8 + v 9))))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

theorem linear {v : Vec} (h : balance 1 v) : (∑ i, v i * z i) = -47.761090859367 := by
  rw [sum10]
  norm_num [z]
  linarith only [h.1,h.2.1,h.2.2]

theorem lower {v : Vec} (hp : ∀ i, 0 < v i) (hb : balance 1 v) :
    -47.761090859367 ≤ cost c v := by
  rw [← linear hb]
  refine EntropyProgram.lower hp (le_trans (b := ∑ i, hi i)
    (Finset.sum_le_sum fun i _ => (bounds i).2) ?_)
  norm_num [hi,Fin.sum_univ_succ]

theorem mass : (∑ i, witness i) = 1.638438116370214 := by
  norm_num [witness,Fin.sum_univ_succ]

theorem witness_range (i) : witness i ∈ Set.Icc 0.0006 1 := by
  fin_cases i <;> norm_num [witness]

theorem witness_pos (i) : 0 < witness i := lt_of_lt_of_le (by norm_num) (witness_range i).1

theorem balanced : balance 1 witness := by norm_num [balance,witness]

theorem upper : cost c witness ≤ -47.76109085935 := by
  have h (i) : witness i ≤ (1+0.00000000001)*(∑ j, witness j)*exp (z i-c i) := by
    rw [mass]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bounds i).1 (by norm_num))
    fin_cases i <;> norm_num [witness,lo]
  have hu := EntropyProgram.upper witness_pos h
  rw [linear balanced,mass] at hu
  linarith

def lift (x : X 10) : Vec := fun i => exp (x i)

theorem lift_pos (x : X 10) (i) : 0 < lift x i := exp_pos _

theorem lift_cost (x : X 10) : cost c (lift x) =
    ∑ i, exp (x i) * (c i + x i - log (∑ j, exp (x j))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [log_div (lift_pos x i).ne' (mass_pos (lift_pos x)).ne']
  simp only [lift,log_exp,add_sub_assoc]

def logPoint : X 10 := WithLp.toLp 2 (fun i => log (witness i))

theorem lift_logPoint : lift logPoint = witness := funext fun i => exp_log (witness_pos i)

theorem logPoint_box : logPoint ∈ box 10 (-100) 100 := by
  intro i
  change -100 ≤ log (witness i) ∧ log (witness i) ≤ 100
  have h : exp (-100) ≤ exp (-7.767975700167) := exp_le_exp.mpr (by norm_num)
  constructor
  · rw [le_log_iff_exp_le (witness_pos i)]
    linarith only [h,q5.2,(witness_range i).1]
  · linarith only [log_le_sub_one_of_pos (witness_pos i),(witness_range i).2]

end Entropy

open Entropy

def p215 : Problem 10 :=
  ⟨fun x => cost c (lift x),{x | balance 1 (lift x) ∧ x ∈ box 10 (-100) 100},
   fill 10 (-2.3), !₂[-3.201212,-1.912060,-0.2444413,-6.537489,-0.7231524,
    -7.267738,-3.596711,-4.017769,-3.287462,-2.335582]⟩

def entropyLinear (rhs : ℝ) : Problem 10 :=
  ⟨fun x => cost c x, {x | balance rhs x ∧ ∀ i, 0.000001 ≤ x i},
   fill 10 0.1, !₂[0.01773548,0.08200180,0.8825646,0.0007233256,0.4907851,
     0.0004335469,0.01727298,0.007765639,0.01984929,0.05269826]⟩

def p216 := entropyLinear 0
def p216Revision := entropyLinear 1

theorem p216_empty : p216.feasible = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  linarith only [hx.1.2.2,hx.2 2,hx.2 6,hx.2 7,hx.2 8,hx.2 9]

theorem p215_reported : p215.reported ∉ p215.feasible := by
  intro h
  have h' := h.1.1
  norm_num [p215,lift] at h'
  linarith only [h',u0.2,u1.2,u2.2,u3.2,u4.2]

theorem p216_reported : p216Revision.reported ∉ p216Revision.feasible := by
  intro h
  have h' := h.1.1
  norm_num [p216Revision,entropyLinear] at h'

theorem p215_bracket : p215.Bracket (-47.761090859367) (-47.76109085935) := by
  refine ⟨fun x h => Entropy.lower (lift_pos x) h.1,logPoint,⟨?_,logPoint_box⟩,?_⟩
  · rw [lift_logPoint]
    exact balanced
  · change cost c (lift logPoint) ≤ _
    rw [lift_logPoint]
    exact Entropy.upper

theorem p216_bracket : p216Revision.Bracket (-47.761090859367) (-47.76109085935) :=
  ⟨fun _ h => Entropy.lower (fun i => lt_of_lt_of_le (by norm_num) (h.2 i)) h.1,
   WithLp.toLp 2 witness,
   ⟨balanced,fun i => le_trans (by norm_num) (witness_range i).1⟩,Entropy.upper⟩

namespace Entropy

theorem uniform {a : ℝ} (ha : 0 < a) :
    cost c (fun _ => a) = a * (-186.577 - 10 * log 10) := by
  have h : a/(10*a) = (10:ℝ)⁻¹ := by field_simp
  simp only [cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,h,log_inv]
  rw [sum10]
  norm_num [c]
  ring

theorem start_range : -209.60285092995 ≤ -186.577 - 10 * log 10 ∧
    -186.577 - 10 * log 10 ≤ -209.60285092993 := by
  have hl : 2.302585092993 ≤ log 10 := (le_log_iff_exp_le (by norm_num)).mpr
    (le_trans u6.2 (by norm_num))
  have hu : log 10 ≤ 2.302585092995 := (log_le_iff_le_exp (by norm_num)).mpr
    (le_trans (by norm_num) u7.1)
  constructor <;> linarith

end Entropy

theorem p215_start : p215.f p215.start ∈ Set.Icc (-21.014539476) (-21.014539475) := by
  change cost c (fun _ => exp (-2.3)) ∈ _
  rw [uniform (exp_pos _)]
  have h := mul_le_mul_of_nonneg_left start_range.1 (exp_pos (-2.3)).le
  have h' := mul_le_mul_of_nonneg_left start_range.2 (exp_pos (-2.3)).le
  constructor <;> linarith only [u5.1,u5.2,h,h']

theorem p216_start : p216.f p216.start ∈ Set.Icc (-20.960285093) (-20.960285092) := by
  change cost c (fun _ => 0.1) ∈ _
  rw [uniform (by norm_num)]
  constructor <;> linarith only [start_range.1,start_range.2]

end SunYuan.TestFunctions
