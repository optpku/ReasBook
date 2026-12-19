/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data

/-!
# Problem 2.10 (Hock–Schittkowski 83)

A supporting line to the reciprocal in the third constraint, combined with
the upper side of the first constraint, controls the third coordinate.
-/

noncomputable section

namespace SunYuan.TestFunctions

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

namespace Process

def cost (x : X 5) : ℝ := 5.3578547*x 2^2 + 0.8356891*x 0*x 4 + 37.293239*x 0 - 40792.141
def first (x : X 5) : ℝ :=
  85.334407 + 0.0056858*x 1*x 4 + 0.0006262*x 0*x 3 - 0.0022053*x 2*x 4
def second (x : X 5) : ℝ :=
  80.51249 + 0.0071317*x 1*x 4 + 0.0029955*x 0*x 1 + 0.0021813*x 2^2 - 90
def third (x : X 5) : ℝ :=
  9.300961 + 0.0047026*x 2*x 4 + 0.0012547*x 0*x 2 + 0.0019085*x 2*x 3 - 20

def allowed (x : X 5) : Prop :=
  first x ∈ Set.Icc 0 92 ∧ second x ∈ Set.Icc 0 20 ∧ third x ∈ Set.Icc 0 5 ∧
    x 0 ∈ Set.Icc 78 102 ∧ x 1 ∈ Set.Icc 33 45 ∧ x 2 ∈ Set.Icc 27 45 ∧
    x 3 ∈ Set.Icc 27 45 ∧ x 4 ∈ Set.Icc 27 45

theorem lower {x : X 5} (h : allowed x) : -30665.53867178332 ≤ cost x := by
  obtain ⟨⟨_,ha⟩,_,⟨hc,_⟩,⟨hx,_⟩,⟨hy,_⟩,⟨hz,_⟩,⟨hw,hw'⟩,⟨ht,_⟩⟩ := h
  unfold first at ha
  unfold third at hc
  have ht' : 0 ≤ x 4 := by linarith only [ht]
  have hw₀ : 0 ≤ x 3 := by linarith only [hw]
  have hz₀ : 0 < x 2 := by linarith only [hz]
  let u : ℝ := 29.99525602568159
  have hl : 10.699039*(2*u-x 2) ≤
      u^2*(0.0047026*x 4 + 0.0012547*x 0 + 0.0019085*x 3) := by
    apply le_of_mul_le_mul_right _ hz₀
    dsimp [u]
    linarith only [hc,sq_nonneg (29.99525602568159 - x 2)]
  have hm : u - 0.09*(x 0-78) ≤ x 2 := by
    rcases le_total u (x 2) with hu|hu
    · exact (sub_le_self u (mul_nonneg (by norm_num) (sub_nonneg.mpr hx))).trans hu
    have hv := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht)
    dsimp [u] at *
    linarith only [hl,hv,ha,hx,hw',mul_le_mul_of_nonneg_right hy ht',
      mul_le_mul_of_nonneg_right hx hw₀]
  have hd := sq_nonneg (x 2 - u)
  dsimp [u] at *
  unfold cost
  linarith only [hm,hl,hd,hx,hw',mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ht)]

end Process

open Process

def p210 : Problem 5 :=
  ⟨cost, {x | allowed x}, !₂[78,33,27,27,27], !₂[78,33,29.99526,45,36.77581]⟩

theorem p210_start : p210.f p210.start = -32217.4310371 ∧ p210.start ∉ p210.feasible := by
  norm_num [p210,cost,allowed,first,second,third]

theorem p210_reported : p210.reported ∈ p210.feasible ∧
    p210.f p210.reported = -30665.53758376620574228 := by
  norm_num [p210,cost,allowed,first,second,third]

theorem p210_bracket : p210.Bracket (-30665.53867178332) (-30665.53867178331) := by
  refine ⟨fun _ h => Process.lower h, !₂[78,33,29.99525602568160,45,36.775812905788205], ?_, ?_⟩ <;>
    norm_num [p210,allowed,first,second,third,cost]

end SunYuan.TestFunctions
