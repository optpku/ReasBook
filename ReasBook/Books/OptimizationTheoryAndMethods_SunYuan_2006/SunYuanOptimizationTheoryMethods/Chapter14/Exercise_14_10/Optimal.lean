/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_10.Calculus

/-! # Certificates for the two kinds of active sets in Exercise 14.10 -/

noncomputable section

namespace SunYuan1410

def first : V := pt 1 0
def half : V := pt (1/2) (1/2)

@[simp] theorem coeff_first (b) : coeff b first = -1 := by simp [coeff, first]
@[simp] theorem coeff_half (b) : coeff b half = b := by simp [coeff, half]; ring

theorem box (z : Fin 2 → ℝ) : linftyNorm z = max |z 0| |z 1| := by
  simpa only [Real.norm_eq_abs, WithLp.ofLp_toLp] using
    (exercise1410LinftyNorm_eq (WithLp.toLp 2 z))

theorem value_first {b x s : ℝ} (h : (1+b)*s ≤ x) :
    val b x s = 1+x-s := max_eq_left (by linarith)

theorem value_second {b x s : ℝ} (h : x ≤ (1+b)*s) :
    val b x s = 1-x+(1+2*b)*s := max_eq_right (by linarith)

theorem value_tie {b x s : ℝ} (h : x = (1+b)*s) :
    val b x s = 1+b*s := by rw [value_first h.ge, h]; ring

theorem value_average (b x s : ℝ) :
    1+b*s ≤ val b x s := by
  unfold val
  linarith [le_max_left (1+x-s) (1-x+(1+2*b)*s), le_max_right (1+x-s) (1-x+(1+2*b)*s)]

def KKT (b x y q r u v : ℝ) (w : V) :=
  IsCompositeNonsmoothAcceptedStepMultiplier (problem b) (pt x y) (pt u v)
    (quad q) linftyNorm r w

theorem kkt_of_corner {b x y q r : ℝ} (hr : 0 < r)
    (hh : (1+b)*(y^2+2*y*r) ≤ x-r) (h : 0 ≤ 2*y - 2*q*r) :
    KKT b x y q r (-r) r first := by
  let a := 2*y - 2*q*r
  have ha : 0 ≤ a := h
  have hp : 0 < 1+a := by positivity
  have hn : linftyNorm (pt (-r) r).ofLp = r := by
    rw [box]; simp [abs_of_pos hr]
  have hJ : compositeNonsmoothJacobianTranspose (problem b).smoothMap (pt x y) =
      !![(1 : ℝ), -1; -(2*y), 2*(1+2*b)*y] := exercise1410JacobianTranspose_eq _ _
  refine ⟨?_, 1+a, hp.le, ![-1/(1+a), a/(1+a)], ?_, ?_, by rw [hn]; ring⟩
  · rw [Chapter14.isSubgradientAt_iff, trial_eq]
    intro z
    rw [scalar_inner]
    change max (z 0) (z 1) ≥ val b (x + -r) (y^2+2*y*r) + _
    rw [value_first (by linarith only [hh] : (1+b)*(y^2+2*y*r) ≤ x + -r)]
    simp [first]
  · intro z
    rw [hn]
    have h₁ := (neg_le_abs (z 0)).trans (show |z 0| ≤ linftyNorm z by rw [box]; exact le_max_left _ _)
    have h₂ := (le_abs_self (z 1)).trans (show |z 1| ≤ linftyNorm z by rw [box]; exact le_max_right _ _)
    simp [dotProduct, Fin.sum_univ_two]
    field_simp
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ha]
  · intro i
    rw [hJ]
    fin_cases i <;> simp [quad, first, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;>
      field_simp <;> (try unfold a) <;> ring

theorem kkt_of_tie {b x y q r u v : ℝ} (hr : 0 < r)
    (hu : |u| ≤ r) (hv : |v| = r)
    (he : x + u = (1+b)*(y^2+2*y*v))
    (hs : (2*b*y + 2*q*v) * v ≤ 0) :
    KKT b x y q r u v half := by
  have hn : linftyNorm (pt u v).ofLp = r := by
    rw [box]; simp only [pt_zero, pt_one, hv, max_eq_right hu]
  have hJ : compositeNonsmoothJacobianTranspose (problem b).smoothMap (pt x y) =
      !![(1 : ℝ), -1; -(2*y), 2*(1+2*b)*y] := exercise1410JacobianTranspose_eq _ _
  let t := 2*b*y + 2*q*v
  have htv : t * v ≤ 0 := hs
  have hv2 : v^2 = r^2 := by rw [← hv, sq_abs]
  refine ⟨?_, -(t*v)/r, div_nonneg (neg_nonneg.mpr htv) hr.le,
    ![0, v/r], ?_, ?_, by rw [hn]; ring⟩
  · rw [Chapter14.isSubgradientAt_iff, trial_eq]
    intro z
    rw [scalar_inner]
    change max (z 0) (z 1) ≥ val b (x+u) (y^2+2*y*v) + _
    rw [value_tie he]
    simp only [half, pt_zero, pt_one, PiLp.sub_apply]
    linarith only [le_max_left (z 0) (z 1), le_max_right (z 0) (z 1)]
  · intro z
    rw [hn]
    have h₀ : v * z 1 ≤ r * linftyNorm z := by
      apply le_trans (le_abs_self _)
      rw [abs_mul, hv]
      exact mul_le_mul_of_nonneg_left (by rw [box]; exact le_max_right _ _) hr.le
    simp [dotProduct, Fin.sum_univ_two]
    field_simp
    linarith only [hv2, h₀]
  · intro i
    rw [hJ]
    fin_cases i <;> simp [half, quad, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    field_simp
    unfold t
    linear_combination -(2*b*y + 2*q*v) * hv2

end SunYuan1410
