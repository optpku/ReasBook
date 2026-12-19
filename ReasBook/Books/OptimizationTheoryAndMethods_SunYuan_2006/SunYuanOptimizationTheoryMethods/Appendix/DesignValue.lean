/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Design

/-!
# Global certificate for the printed Problem 2.3

The numerical values on p. 639 do not agree with the displayed function.
Monotonicity reduces the lower bound to the boundary, without needing to
assume the other inequality constraints are active.
-/

noncomputable section

namespace SunYuan.TestFunctions

open Real

namespace Design

theorem exp0 : exp 0.35 ∈ Set.Icc 1.419067548593255 1.41906754859326 := by
  refine ExpBounds.bracket _ _ _ 1.005483730909781348 1.005483730909781362 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem exp1 : exp 0.45 ∈ Set.Icc 1.568312185490164 1.568312185490174 := by
  refine ExpBounds.bracket _ _ _ 1.007056027275979468 1.007056027275979482 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem exp2 : exp 0.3500004207683988348 ∈ Set.Icc 1.419068145692161 1.419068145692166 := by
  refine ExpBounds.bracket _ _ _ 1.005483737520340418 1.005483737520340432 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem lower {x y : ℝ} (hm : 700 ≤ x*y) (hx : x ≤ 75)
    (hy : 0 ≤ y) (hz : y ≤ 65) : 13.35670821326 ≤ objective x y := by
  have hl : 9 ≤ y := by linarith only [hm,mul_le_mul_of_nonneg_right hx hy]
  have hp : 0 < y := by linarith
  have h := polynomial_cert hl hz
  rw [← identity hp] at h
  have h' := nonneg_of_mul_nonneg_left h (show 0 < y^4*(y+1) by positivity)
  refine le_trans ?_ (monotone (by positivity) ((div_le_iff₀ hp).mpr hm) hx hy hz)
  have he : 0.0005*(700/y)*y = 0.35 := by
    field_simp
    ring
  unfold objective
  rw [he]
  linarith only [h',exp0.1]

end Design

open Design

def p23 : Problem 2 :=
  ⟨fun x => objective (x 0) (x 1),
    {x | 700 ≤ x 0*x 1 ∧ x 0^2/125 ≤ x 1 ∧ 5*(x 0-55) ≤ (x 1-50)^2 ∧
      x 0 ∈ Set.Icc 0 75 ∧ x 1 ∈ Set.Icc 0 65},
    !₂[90,10],!₂[13.55010424,51.66018129]⟩

theorem p23_start : p23.start ∉ p23.feasible ∧
    p23.f p23.start ∈ Set.Icc 1115.09299943 1115.09299944 := by
  have h := exp1
  norm_num [p23,objective,poly,a,b,c,d] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem p23_reported : p23.reported ∈ p23.feasible ∧
    p23.f p23.reported ∈ Set.Icc 15.50408009 15.50408010 := by
  have h := exp2
  norm_num [p23,objective,poly,a,b,c,d] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem p23_bracket : p23.Bracket 13.35670821326 13.35670821327 := by
  refine ⟨fun _ h => Design.lower h.1 h.2.2.2.1.2 h.2.2.2.2.1 h.2.2.2.2.2,
    !₂[700/56.42217811,56.42217811],?_,?_⟩
  · norm_num [p23]
  · have h := exp0.2
    norm_num [p23,objective,poly,a,b,c,d] at h ⊢
    linarith only [h]

end SunYuan.TestFunctions
