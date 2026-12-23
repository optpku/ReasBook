/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Problem 2.12 (Hock–Schittkowski 93)

A geometric-programming certificate. The two lines of the second constraint
form one budget. The twelve weights give each log coordinate the same total,
147.9211438150836. Thus only the product constraint is needed after summing.
-/

noncomputable section

namespace SunYuan.TestFunctions

open Real

namespace Geometric

def cost (x : X 6) : ℝ :=
  (0.0204 + 0.0607*x 4^2)*x 0*x 3*(x 0+x 1+x 2) +
    (0.0187 + 0.0437*x 5^2)*x 1*x 2*(x 0+1.57*x 1+x 3)

def budget (x : X 6) : ℝ :=
  0.00062*x 0*x 3*x 4^2*(x 0+x 1+x 2) + 0.00058*x 1*x 2*x 5^2*(x 0+1.57*x 1+x 3)

def mass (x : X 6) : ℝ := x 0*x 1*x 2*x 3*x 4*x 5

structure Ratio (x r t : ℝ) : Prop where
  pos : 0 < x
  base : 0 < r
  log_eq : t = log (x / r)

variable {x r t y s u : ℝ}

theorem Ratio.mul (a : Ratio x r t) (b : Ratio y s u) : Ratio (x*y) (r*s) (t+u) :=
  ⟨mul_pos a.pos b.pos, mul_pos a.base b.base, by
    rw [a.log_eq,b.log_eq,← div_mul_div_comm, log_mul (div_pos a.pos a.base).ne'
      (div_pos b.pos b.base).ne']⟩

theorem Ratio.term (h : Ratio x r t) (w q : ℝ) (hw : 0 ≤ w) (hq : w ≤ q*r) :
    w*(1+t) ≤ q*x := by
  have hl : 1+t ≤ x/r := by
    rw [h.log_eq]
    linarith only [log_le_sub_one_of_pos (div_pos h.pos h.base)]
  refine (mul_le_mul_of_nonneg_left hl hw).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ h.base]
  exact (mul_le_mul_of_nonneg_right hq h.pos.le).trans_eq (by ring)

theorem Ratio.nonneg (h : Ratio x r t) (hr : r ≤ x) : 0 ≤ t :=
  h.log_eq.symm ▸ log_nonneg ((one_le_div h.base).mpr hr)

theorem pos_of_mass {v : X 6} (hm : 2070 ≤ mass v) (hn : ∀ i, 0 ≤ v i) (i) : 0 < v i := by
  by_contra! h
  have hz := le_antisymm h (hn i)
  have he : mass v = 0 := by
    fin_cases i
    · change v 0 = 0 at hz
      simp [mass,hz]
    · change v 1 = 0 at hz
      simp [mass,hz]
    · change v 2 = 0 at hz
      simp [mass,hz]
    · change v 3 = 0 at hz
      simp [mass,hz]
    · change v 4 = 0 at hz
      simp [mass,hz]
    · change v 5 = 0 at hz
      simp [mass,hz]
  linarith

set_option maxHeartbeats 1200000 in
theorem lower {v : X 6} (hm : 2070 ≤ mass v) (hb : budget v ≤ 1) (hn : ∀ i, 0 ≤ v i) :
    135.0759628291318 ≤ cost v := by
  have h0 := Ratio.mk (pos_of_mass hm hn 0) (by norm_num : (0:ℝ) < 5.33266633552881) rfl
  have h1 := Ratio.mk (pos_of_mass hm hn 1) (by norm_num : (0:ℝ) < 4.65674405917202) rfl
  have h2 := Ratio.mk (pos_of_mass hm hn 2) (by norm_num : (0:ℝ) < 10.43299194046828) rfl
  have h3 := Ratio.mk (pos_of_mass hm hn 3) (by norm_num : (0:ℝ) < 12.08230634006369) rfl
  have h4 := Ratio.mk (pos_of_mass hm hn 4) (by norm_num : (0:ℝ) < 0.75260743622383) rfl
  have h5 := Ratio.mk (pos_of_mass hm hn 5) (by norm_num : (0:ℝ) < 0.87865087465914) rfl
  have ht := (((((h0.mul h1).mul h2).mul h3).mul h4).mul h5).nonneg
    (le_trans (by norm_num) hm)
  have t0 := ((h0.mul h3).mul h0).term 7.00920612474434 0.0204
    (by norm_num) (by norm_num)
  have t1 := ((h0.mul h3).mul h1).term 6.12078028648682 0.0204
    (by norm_num) (by norm_num)
  have t2 := ((h0.mul h3).mul h2).term 13.71302579374468 0.0204
    (by norm_num) (by norm_num)
  have t3 := ((h1.mul h2).mul h0).term 4.8448156724019 0.0187
    (by norm_num) (by norm_num)
  have t4 := ((h1.mul h2).mul h1).term 6.64224467343617 0.029359
    (by norm_num) (by norm_num)
  have t5 := ((h1.mul h2).mul h3).term 10.97697538754729 0.0187
    (by norm_num) (by norm_num)
  have t6 := ((((h0.mul h3).mul h0).mul h4).mul h4).term 19.31247095688663 0.09923438193307406
    (by norm_num) (by norm_num)
  have t7 := ((((h0.mul h3).mul h1).mul h4).mul h4).term 16.86459057024341 0.09923438193307406
    (by norm_num) (by norm_num)
  have t8 := ((((h0.mul h3).mul h2).mul h4).mul h4).term 37.78351038041176 0.09923438193307406
    (by norm_num) (by norm_num)
  have t9 := ((((h1.mul h2).mul h0).mul h5).mul h5).term 15.95106694853309 0.07974829277610154
    (by norm_num) (by norm_num)
  have t10 := ((((h1.mul h2).mul h1).mul h5).mul h5).term 21.86892064399004 0.1252048196584794178
    (by norm_num) (by norm_num)
  have t11 := ((((h1.mul h2).mul h3).mul h5).mul h5).term 36.14058431501867 0.07974829277610154
    (by norm_num) (by norm_num)
  unfold budget at hb
  unfold cost
  linear_combination t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 + t11 +
    147.9211438150836 * ht + 62.152228924313 * hb

end Geometric

open Geometric

def p212 : Problem 6 :=
  ⟨cost, {x | 2070 ≤ mass x ∧ budget x ≤ 1 ∧ ∀ i, 0 ≤ x i},
   !₂[5.54,4.4,12.02,11.82,0.702,0.852], !₂[5.332666,4.656744,10.43299,12.08230,0.7526074,0.87865084]⟩

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  val_five val_six val_seven val_eight val_nine

theorem p212_start : p212.f p212.start = 137.0664371889887296 := by
  norm_num [p212,cost,Matrix.cons_val]

theorem p212_reported : p212.reported ∉ p212.feasible := by
  intro h
  have h' := h.1
  norm_num [p212,mass,Matrix.cons_val] at h'

theorem p212_bracket : p212.Bracket 135.0759628291318 135.075962829152 := by
  refine ⟨fun _ h => Geometric.lower h.1 h.2.1 h.2.2,
    !₂[5.33266633552881,4.65674405917202,10.43299194046845,12.08230634006369,
      0.75260743622382,0.87865087465914], ?_, ?_⟩ <;>
    norm_num [p212,Geometric.cost,mass,budget,Fin.forall_iff_succ,Matrix.cons_val]

end SunYuan.TestFunctions
