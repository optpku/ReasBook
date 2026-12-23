/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.ScaledObjective
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Example

/-!
# The true Hessian and the scaled least-eigenvalue directions along the orbit
-/

noncomputable section

namespace SunYuan.ScaledWells

open Filter Topology Module.End
open SunYuan.WolfeWells (W r a b x root alt b_pos b_succ even_limit odd_limit no_limit)
local notation "V" => EuclideanSpace ℝ (Fin 2)

def μ (k : ℕ) : ℝ := -(b k ^ 6)
def d (k : ℕ) : V := b k ^ 3 • WolfeWells.d k
def s (k : ℕ) : V := W 0 (-(b k ^ 7)/2)
def α (k : ℕ) : ℝ := (b k ^ 3)⁻¹

theorem value (k : ℕ) : F (x k) = b k ^ 6 * ω^2 + b k ^ 8 / 16 := by
  have he : profile (b k) = b k ^ 6 * ω^2 := (at_power k).1
  simp [F, r, x, W, root, he]
  ring

theorem grad (k : ℕ) : gradient F (x k) = W 0 (b k ^ 7 / 2) := by
  have he : G (b k) = 0 := (at_power k).2.1
  rw [gradient_formula]
  ext i
  fin_cases i <;> simp [g₁, g₂, r, x, W, root, he]
  ring

theorem neg_grad (k : ℕ) : s k = -gradient F (x k) := by
  rw [grad]
  ext i
  fin_cases i <;> simp [W, s, neg_div]

theorem hessian (k : ℕ) (v : V) :
    hessianAt F (x k) v = W (μ k * v 0) (7/2 * b k ^ 6 * v 1) := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp := p.hasFDerivAt (x := x k)
  have hq := q.hasFDerivAt (x := x k)
  have hr := hp.mul (hp.sub_const 1)
  have ht := (deriv_G (q (x k))).comp_hasFDerivAt (x k) hq
  have h8 := (hr.pow 4).const_mul 8
  have hu := (((hp.const_mul 2).sub_const 1).mul hr).mul
    ((((hr.pow 2).const_mul 32).mul ((hq.pow 6).const_add 1)).sub (hq.pow 6))
  have hv := (ht.add ((hq.pow 7).mul_const ((2:ℝ)⁻¹))).add
    (((hq.pow 5).const_mul 6).mul (h8.sub ((hr.pow 2).mul_const ((2:ℝ)⁻¹))))
  have hh := (hu.smul_const (W 1 0)).add (hv.smul_const (W 0 1))
  have he : H (b k) = 0 := (at_power k).2.2
  change fderiv ℝ (gradient F) (x k) v = _
  rw [show gradient F = _ from funext gradient_formula]
  erw [hh.fderiv]
  ext i
  rcases alt k with hz|hz <;> fin_cases i <;>
    simp [p,q,x,W,hz,he,μ] <;> ring_nf
  simp

theorem least (k : ℕ) :
    IsLeast {v : ℝ | HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt F (x k))) v}
      (μ k) := by
  apply WolfeWells.least_diag _ (hessian k)
  unfold μ
  linarith [show 0 ≤ (b k)^6 by positivity]

theorem direction (k : ℕ) : hessianAt F (x k) (d k) = μ k • d k := by
  rw [hessian]
  ext i
  fin_cases i <;> simp [d, WolfeWells.d, W, μ]

theorem exact_size (k : ℕ) : ‖d k‖^2 = -μ k := by
  have hb := b_pos k
  rw [d, norm_smul, Real.norm_of_nonneg (by positivity), WolfeWells.dir_norm, mul_one, μ]
  ring

theorem norm_le (k : ℕ) : ‖d k‖ ≤ 1 := by
  have hb := b_pos k
  rw [d, norm_smul, Real.norm_of_nonneg (by positivity), WolfeWells.dir_norm, mul_one]
  exact pow_le_one₀ hb.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem curve (k : ℕ) : hessianQuadraticAt F (x k) (d k) = -(b k ^ 12) := by
  rw [hessianQuadraticAt, direction, real_inner_smul_right,
    real_inner_self_eq_norm_sq, exact_size, μ]
  ring

theorem pair_s (k : ℕ) : inner ℝ (s k) (gradient F (x k)) = -(b k ^ 14)/4 := by
  rw [grad]
  simp [s, W, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem pair_d (k : ℕ) : inner ℝ (d k) (gradient F (x k)) = 0 := by
  rw [grad]
  simp [d, WolfeWells.d, W, PiLp.inner_apply, Fin.sum_univ_two]

theorem initial (k : ℕ) : negativeCurvatureInitialCurvature F (x k) (s k) (d k) =
    -(b k ^ 14)/2 - b k ^ 12 := by
  rw [negativeCurvatureInitialCurvature, pair_s, curve]
  ring

end SunYuan.ScaledWells
