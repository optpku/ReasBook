/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.TwoDimensional
import ReasLib.LinearAlgebra.Matrix.IdentityMatrixNotation

namespace BFGS

theorem identity_eq_one (n : ℕ) :
    Matrix.identity (α := ℝ) (n := n) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  exact (Matrix.one_apply (α := ℝ) (i := i) (j := j)).symm

variable {n : ℕ}
local notation "Vn" => EuclideanSpace ℝ (Fin n)

/-- The first geometric condition fixes the sign once the second one holds. -/
theorem initialStep (F : Vn → ℝ) (hd : Differentiable ℝ F)
    (hc : StrictConvexOn ℝ Set.univ F) {a b : Vn} (hab : a ≠ b)
    (hg : gradient F a ≠ 0)
    (hspan : b - a ∈ Submodule.span ℝ {gradient F a})
    (ho : inner ℝ (gradient F b) (b - a) = 0) :
    ∃ β : ℝ, 0 < β ∧ b - a = (-β) • gradient F a := by
  obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp hspan
  have h := BFGS.inner_gradient_sub_pos_of_strictConvexOn F hd hc hab
  rw [inner_sub_left, ho, ← he, real_inner_smul_right] at h
  have hn : c < 0 := by
    by_contra! hnonneg
    exact (not_lt_of_ge (sub_nonpos.mpr
      (mul_nonneg hnonneg (real_inner_self_pos.mpr hg).le))) h
  exact ⟨-c, neg_pos.mpr hn, by rw [neg_neg, he]⟩

/-- Quokka #29, lem:bfgs-realization. No sign assumption on the initial step. -/
theorem realization (V : Submodule ℝ Vn) (F : Vn → ℝ) (x : ℕ → Vn)
    {m : ℝ} (hdim : Module.finrank ℝ V = 2) (hd : Differentiable ℝ F)
    (hm : 0 < m) (hc : StrongConvexOn Set.univ m F)
    (hinj : Function.Injective x) (hx : ∀ k, x k ∈ V)
    (hg : ∀ k, gradient F (x k) ∈ V) (hne : ∀ k, gradient F (x k) ≠ 0)
    (hfirst : x 1 - x 0 ∈ Submodule.span ℝ {gradient F (x 0)})
    (ho : ∀ k, inner ℝ (gradient F (x (k + 1))) (x (k + 1) - x k) = 0)
    (hs : ∀ k, gradient F (x (k + 2)) ∈
      Submodule.span ℝ {gradient F (x (k + 1)) - gradient F (x k)}) :
    ∃ B α, BFGS.IsTrajectory F 1 x B α ∧ ∀ k, (B k).IsBlockIdentityOn V := by
  obtain ⟨β, hβ, hf⟩ := initialStep F hd (hc.strictConvexOn hm)
    (hinj.ne (by decide : (0 : ℕ) ≠ 1)) (hne 0) hfirst (ho 0)
  exact BFGS.existsTrajectory_of_twoDimensionalRelations V F x m β hdim hd hm hc hinj hx hg
    ho hs (fun k => hne (k + 2)) hβ hf

end BFGS
