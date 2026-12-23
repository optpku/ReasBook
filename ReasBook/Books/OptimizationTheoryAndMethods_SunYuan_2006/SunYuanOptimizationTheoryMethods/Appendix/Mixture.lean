/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import Mathlib.Analysis.Real.Sqrt

/-!
# Problem 2.9 (Hock–Schittkowski 73)

Use a rational support of the square root and a nearby point on the
intersection of the two active linear constraints.
-/

noncomputable section

namespace SunYuan.TestFunctions

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

namespace Mixture

def risk (x : X 4) := 0.28*x 0^2 + 0.19*x 1^2 + 20.5*x 2^2 + 0.62*x 3^2
def price (x : X 4) := 24.55*x 0 + 26.75*x 1 + 39*x 2 + 40.50*x 3
def mean (x : X 4) := 12*x 0 + 11.9*x 1 + 41.8*x 2 + 52.1*x 3 - 21

def a : ℝ := 0.6355215686350648
def b : ℝ := 0.312701880751524
def c : ℝ := 0.0517765506134112

def candidate : X 4 := !₂[a,0,b,c]
def product (x : X 4) := 0.28*a*x 0 + 20.5*b*x 2 + 0.62*c*x 3

theorem support (x : X 4) : product x ≤ 1.45577855683466 * Real.sqrt (risk x) := by
  have h : 0 ≤ risk x := by unfold risk; positivity
  by_cases hn : product x < 0
  · exact hn.le.trans (by positivity)
  rw [← sq_le_sq₀ (le_of_not_gt hn) (by positivity), mul_pow, Real.sq_sqrt h]
  have hg : (product x)^2 ≤ (risk candidate) * risk x := by
    norm_num [risk,product,candidate]
    linarith only [sq_nonneg (a*x 1),sq_nonneg (b*x 1),sq_nonneg (c*x 1),
      sq_nonneg (a*x 2 - b*x 0),sq_nonneg (a*x 3 - c*x 0),
      sq_nonneg (b*x 3 - c*x 2)]
  exact hg.trans (mul_le_mul_of_nonneg_right (by norm_num [risk,candidate,a,b,c]) h)

theorem risk_upper : Real.sqrt (risk candidate) ≤ 1.45577855683466 :=
  Real.sqrt_le_iff.mpr (by norm_num [risk,candidate,a,b,c])

end Mixture

open Mixture

def p29 : Problem 4 :=
  ⟨price, {x | 0 ≤ 2.3*x 0 + 5.6*x 1 + 11.1*x 2 + 1.3*x 3 - 5 ∧
    0 ≤ mean x - 1.645 * Real.sqrt (risk x) ∧
    x 0 + x 1 + x 2 + x 3 = 1 ∧ ∀ i, 0 ≤ x i},
    fill 4 1, !₂[0.6355216,-0.0000000000012,0.3127019,0.05177655]⟩

theorem p29_start : p29.f p29.start = 130.8 := by norm_num [p29,price]

theorem p29_reported : p29.reported ∉ p29.feasible := by
  intro h
  have h' := h.2.2.2 1
  norm_num [p29] at h'

theorem p29_bracket : p29.Bracket 29.89437815914 29.89437815915 := by
  constructor
  · rintro x ⟨h₁,h₂,h₃,h₄⟩
    have h := support x
    unfold product a b c at h
    unfold mean at h₂
    change _ ≤ price x
    unfold price
    linarith only [h₁,h₂,h₃,h₄ 0,h₄ 1,h₄ 2,h₄ 3,h]
  refine ⟨candidate,⟨?_,?_,?_,?_⟩,?_⟩
  · norm_num [candidate,a,b,c]
  · have hs := risk_upper
    unfold mean
    simp only [candidate] at *
    norm_num [a,b,c] at *
    linarith
  · norm_num [candidate,a,b,c]
  · intro i
    fin_cases i <;> norm_num [candidate,a,b,c]
  · norm_num [p29, price,candidate,a,b,c]

end SunYuan.TestFunctions
