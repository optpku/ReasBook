/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileOutside
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinates for the two-dimensional Euclidean model
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open InnerProductSpace
open scoped RealInnerProductSpace Gradient

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pair (x y : ℝ) : Plane := !₂[x,y]

@[simp] theorem pair₀ (x y : ℝ) : pair x y 0 = x := rfl
@[simp] theorem pair₁ (x y : ℝ) : pair x y 1 = y := rfl

theorem two {x y : Plane} (h₀ : x 0=y 0) (h₁ : x 1=y 1) : x=y := by
  ext i
  fin_cases i
  · exact h₀
  exact h₁

@[simp] theorem pair_eq (x : Plane) : pair (x 0) (x 1) = x := two rfl rfl

theorem inner_eq (x y : Plane) : ⟪x,y⟫ = x 0*y 0+x 1*y 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp only [Real.inner_apply]

theorem norm_radius (x : Plane) : ‖x‖ = radius (x 0) (x 1) := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,radius]

theorem norm_sq (x : Plane) : ‖x‖^2 = (x 0)^2+(x 1)^2 := by rw [norm_radius,rsq]

theorem coord_le (p : Plane) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p i

theorem coord_diff (p q : Plane) (i : Fin 2) : |p i-q i| ≤ ‖p-q‖ :=
  coord_le (p-q) i

def atCoord (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem atCoord_apply (i : Fin 2) (p : Plane) : atCoord i p = p i := rfl

theorem deriv_coord (x : Plane) (i : Fin 2) :
    HasFDerivAt (fun p : Plane => p i) (atCoord i) x :=
  (atCoord i).hasFDerivAt

theorem deriv_first {f : ℝ → ℝ} {h₁ : ℝ} (x : Plane) (hf : HasDerivAt f (h₁) (x 0)) :
    HasFDerivAt (fun p : Plane => f (p 0)) (h₁ • atCoord 0) x :=
  hf.comp_hasFDerivAt (f:=fun p : Plane => p 0) x (deriv_coord x 0)

theorem deriv_second {f : ℝ → ℝ} {h₁ : ℝ} (x : Plane) (hf : HasDerivAt f (h₁) (x 1)) :
    HasFDerivAt (fun p : Plane => f (p 1)) (h₁ • atCoord 1) x :=
  hf.comp_hasFDerivAt (f:=fun p : Plane => p 1) x (deriv_coord x 1)

theorem pair_sum (x y : ℝ) : pair x y = x • pair 1 0 + y • pair 0 1 := by
  apply two <;> simp

theorem inner_pair (x y : ℝ) (p : Plane) : ⟪pair x y,p⟫ = x*p 0 + y*p 1 :=
  inner_eq _ _

def row (x y : ℝ) : Plane →L[ℝ] ℝ :=
  (x • atCoord 0) + (y • atCoord 1)

@[simp] theorem row_apply (x y : ℝ) (p : Plane) :
    row x y p = x*p 0+y*p 1 := by simp [row]

theorem deriv_row {f : Plane → ℝ} {p : Plane} {L : Plane →L[ℝ] ℝ}
    {x y : ℝ} (hf : HasFDerivAt f L p)
    (he : ∀ u, L u = x*u 0 + y*u 1) : HasFDerivAt f (row x y) p := by
  have hl : L = row x y := by ext u; rw [he,row_apply]
  rwa [← hl]

theorem grad_row {f : Plane → ℝ} {p : Plane} {x y : ℝ}
    (hf : HasFDerivAt f (row x y) p) : HasGradientAt f (pair x y) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have ht : toDual ℝ Plane (pair x y) = row x y := by
    ext u
    rw [toDual_apply_apply,inner_pair,row_apply]
  rwa [ht]

theorem norm_gradient {x : Plane} (hx : x ≠ 0) :
    HasFDerivAt (fun p : Plane => ‖p‖) (row (x 0/‖x‖) (x 1/‖x‖)) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have h := ((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq).sqrt (pow_ne_zero 2 hn)
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at h
  apply deriv_row h
  intro u
  simp [inner_eq,two_smul]
  field_simp
  ring

end Profile

end AcceleratedCubic.Excursion
