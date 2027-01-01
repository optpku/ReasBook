/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace BFGS.Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]
variable (o : Orientation ℝ V (Fin 2)) (g : V) (p d e : ℝ)

local notation "J" => o.rightAngleRotation

def point := g + d • J g

def step := ((d - p) / (1 + p ^ 2)) • (J g - p • g)

theorem inner_point :
    inner ℝ (point o g p) (point o g d) = (1 + p * d) * ‖g‖ ^ 2 := by
  simp only [point, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, o.inner_comp_rightAngleRotation, show inner ℝ g (J g) = 0 by simp,
    o.inner_rightAngleRotation_self, real_inner_self_eq_norm_sq]
  ring

theorem point_norm : ‖point o g d‖ = Real.sqrt (1 + d ^ 2) * ‖g‖ := by
  have h := inner_point o g d d
  rw [real_inner_self_eq_norm_sq, ← sq] at h
  rw [← Real.sqrt_sq (norm_nonneg (point o g d)), h,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g)]

theorem perturbation (hd : 0 ≤ d) : ‖g - point o g d‖ = d * ‖g‖ := by
  simp [point, norm_smul, abs_of_nonneg hd]

theorem projection (hg : g ≠ 0) :
    point o g d - (inner ℝ (point o g p) (point o g d) / ‖point o g p‖ ^ 2) •
      point o g p = step o g p d := by
  have h := norm_pos_iff.mpr hg
  rw [inner_point, point_norm, mul_pow, Real.sq_sqrt (by positivity),
    mul_div_mul_right _ _ (by positivity : ‖g‖ ^ 2 ≠ 0)]
  unfold point step
  match_scalars <;> field_simp <;> ring

theorem step_norm :
    ‖step o g p d‖ = |d - p| / Real.sqrt (1 + p ^ 2) * ‖g‖ := by
  have h : J g - p • g = J (point o g p) := by
    simp [point, sub_eq_add_neg]
  have hp : 0 < 1 + p ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + p ^ 2) := by positivity
  rw [step, h, norm_smul, LinearIsometryEquiv.norm_map, point_norm, Real.norm_eq_abs,
    abs_div, abs_of_pos hp]
  field_simp
  ring_nf
  simp [Real.sq_sqrt hp.le]
  ring

theorem orthogonal :
    inner ℝ (step o g p d) (point (-o) (step o g p d) e - point o g d) = 0 := by
  rw [inner_sub_right, show point (-o) (step o g p d) e =
      step o g p d + e • (-o).rightAngleRotation (step o g p d) from rfl,
      inner_add_right, real_inner_smul_right, (-o).inner_rightAngleRotation_swap,
      (-o).inner_rightAngleRotation_self]
  simp only [step, point, inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, o.inner_comp_rightAngleRotation,
    show inner ℝ g (J g) = 0 by simp, o.inner_rightAngleRotation_self]
  field_simp
  ring

theorem parallel :
    step (-o) (step o g p d) d e ∈ Submodule.span ℝ {step o g p d - g} := by
  apply Submodule.mem_span_singleton.mpr
  refine ⟨-((e - d) / (1 + d ^ 2)) * (d - p), ?_⟩
  simp only [step, o.rightAngleRotation_neg_orientation, map_smul, map_sub,
    o.rightAngleRotation_rightAngleRotation]
  match_scalars <;> field_simp <;> ring

theorem first :
    point (-o) (step o g 0 d) e - point o g d ∈ Submodule.span ℝ {g} := by
  apply Submodule.mem_span_singleton.mpr
  refine ⟨e * d - 1, ?_⟩
  simp [point, step]
  module

end BFGS.Projection
