/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Region

/-!
# Sun and Yuan, Theorem 5.4.24: exact line search
-/

open Filter Topology RestrictedBroydenAmbient Matrix QuasiNewton.Broyden
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

variable {D : Set (Point n)} {f : Point n → ℝ}

open RestrictedBroydenAnalysis

theorem RestrictedBroydenRun.matrices_posDef_of_initial_posDef
    (A : RestrictedBroydenRun D f) (hB : A.B0.PosDef) : ∀ k, (A.B k).PosDef :=
  matrices A hB

namespace RestrictedBroydenAnalysis

variable (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenRun D f) (hB : A.B0.PosDef)
    (hexact : (A.toGeneralQuasiNewtonMethod (matrices A hB)).HasExactLineSearchOnNonnegativeRay)

include hexact

theorem exact_orthogonal (k : ℕ) : ⟪s A k,A.g (k+1)⟫ = 0 := by
  have he := SunYuanBFGS.exactLineSearch_stepOrthogonal f _ hexact k
  rw [dot_inner,real_inner_comm] at he
  exact he

theorem exact_comparison (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    f (A.x (k+1)) ≤ f (A.x k + t • A.d k) := by
  rw [A.update]
  exact (isMinOn_iff.mp (RestrictedBroydenRun.exactLineSearch_isMinOn
    (matrices A hB) hexact k)) t ht

theorem exact_mono (k : ℕ) : f (A.x (k+1)) ≤ f (A.x k) := by
  simpa using exact_comparison A hB hexact k (le_refl (0 : ℝ))

/-- Midpoint comparison and strong convexity give a uniform multiple
of the squared step norm as a lower bound on the objective drop. -/
theorem exact_drop (hr : Region h A) (k : ℕ) :
    h.m / 4 * ‖s A k‖ ^ 2 ≤ f (A.x k) - f (A.x (k+1)) := by
  obtain ⟨U,hU,hm⟩ := hr.strong
  have hmid := exact_comparison A hB hexact k (half_pos (A.stepSize_pos k)).le
  have he : A.x k + (A.α k / 2) • A.d k =
      (1/2 : ℝ) • A.x k + (1/2 : ℝ) • A.x (k+1) := by
    rw [A.update]
    module
  rw [he] at hmid
  have hconv := hU.2 (hm k) (hm (k+1)) (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  rw [norm_sub_rev] at hconv
  simp only [smul_eq_mul] at hconv
  unfold s
  linarith only [hconv,hmid]

theorem exact_progress (hr : Region h A) : Search A := by
  obtain ⟨L,hL,hb⟩ := hr.secants
  refine ⟨(h.m / 4) / L,div_pos (div_pos h.m_pos (by norm_num)) hL,fun k => ?_⟩
  have he : d A k = -⟪s A k,A.g k⟫ := by
    rw [d,y,inner_sub_right,exact_orthogonal A hB hexact,zero_sub]
  have hd : d A k ≤ L * ‖s A k‖ ^ 2 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hb k) (norm_nonneg (s A k))).trans_eq (by ring))
  have hq : h.m / 4 / L * d A k ≤ f (A.x k) - f (A.x (k+1)) := by
    refine le_trans ?_ (exact_drop h A hB hexact hr k)
    have hm := h.m_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left hd (div_pos hm (by norm_num : (0:ℝ)<4)).le]
  rw [show ⟪s A k,A.g k⟫ ^ 2 = d A k ^ 2 by rw [he, neg_sq], sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (dp A k).le

theorem exact_alpha (hr : Region h A) : Tendsto A.α atTop (𝓝 1) := by
  have hs := exact_progress h A hB hexact hr
  refine QuasiNewton.tendsto_one_of_orthogonal_secant
    (B := fun k => act (A.B k)) (grad_strict h)
    (iterates_converge h A hB hr.secants hs) h.m_pos (quadratic h) (.of_forall (sn A))
    (.of_forall (secant_eq A hB)) (.of_forall fun k => ?_)
    (normalized_error h A hB hr.secants hs)
  rw [grad_eq]
  exact exact_orthogonal A hB hexact k

theorem exact_rate (hr : Region h A) : HasSuperlinearConvergenceTo A.x h.xStar :=
  rate h A hB hr.secants (exact_progress h A hB hexact hr) (exact_alpha h A hB hexact hr)

end RestrictedBroydenAnalysis

/-- Theorem 5.4.24 for a localized initial sublevel set. Exact line
search gives orthogonality, so no Wolfe step-selection rule is needed. -/
theorem RestrictedBroydenRun.convergesQSuperlinearly_of_exactLineSearch_local
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenRun D f)
    (hstart : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    (hB : A.B0.PosDef)
    (he : (A.toGeneralQuasiNewtonMethod
      (A.matrices_posDef_of_initial_posDef hB)).HasExactLineSearchOnNonnegativeRay) :
    A.ConvergesQSuperlinearlyTo h.xStar :=
  exact_rate h A hB he (local_region h A (exact_mono A hB he) hstart)

/-- Theorem 5.4.24 on the whole space with an arbitrary positive
definite initial matrix and a nonterminating restricted Broyden run. -/
theorem RestrictedBroydenRun.convergesQSuperlinearly_of_exactLineSearch
    (f : Point n → ℝ)
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions Set.univ f)
    (A : RestrictedBroydenRun Set.univ f)
    (hB : A.B0.PosDef)
    (he : (A.toGeneralQuasiNewtonMethod
      (A.matrices_posDef_of_initial_posDef hB)).HasExactLineSearchOnNonnegativeRay) :
    A.ConvergesQSuperlinearlyTo h.xStar :=
  exact_rate h A hB he (global_region h A rfl (exact_mono A hB he))

end
