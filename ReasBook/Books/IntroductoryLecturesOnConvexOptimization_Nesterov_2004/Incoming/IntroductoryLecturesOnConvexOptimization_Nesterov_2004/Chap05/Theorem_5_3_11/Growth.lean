/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 381–382.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Centering
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Initial
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Stop

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace

noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open BarrierPathFollowingScheme

namespace BarrierPathFollowingOrbit

variable {D : Set E} {ν : NNReal} {F : E → ℝ}
  [hs : IsSelfConcordantBarrierOnWith D ν F]
  {c : E} {x₀ : D} {β γ : ℝ} (p : BarrierPathFollowingOrbit c F ν x₀ β γ)

variable [hp : HasPositiveDefiniteHessianOn D F]
  [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]
include hp hcl

theorem geometric_lower (xStar : D) (hm : IsMinOn F D (xStar : E))
    (hstar : (hessian F (xStar : E)).det ≠ 0)
    (hc : c ≠ 0) (hshort : IsShortStepBarrierPathFollowingParameters β γ)
    (k : ℕ) (hk : 1 ≤ k) :
    (γ * (1 - 2 * β)) / ((1 - β) * hessianDualNormVector F xStar hstar c) *
      (1 + γ / (β + Real.sqrt (ν : ℝ))) ^ (k - 1) ≤ p.t k := by
  let a (j : ℕ) := barrierPathFollowingObjectiveNorm F c (p.x j) (p.hessian_nondegenerate j)
  let b := hessianDualNormVector F xStar hstar c
  let q := β + Real.sqrt (ν : ℝ)
  let head := (γ * (1 - 2 * β)) / ((1 - β) * b)
  have ha (j : ℕ) : 0 < a j := norm_pos (ν := ν) (p.mem_domain j) (p.hessian_nondegenerate j) hc
  have hb : 0 < b := norm_pos (ν := ν) xStar.2 hstar hc
  have hu := hshort.beta_lt_half
  have hg := hshort.gamma_pos
  have hβ := hshort.beta_nonneg
  have hn := parameter_pos_of_ne_zero (ν := ν) (F := F) xStar.2 hc
  have hq : 0 < q := by unfold q; positivity
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - 2 * β := by linarith
  have h0 : 0 < head := by unfold head; positivity
  have hbase : head ≤ p.t 1 := by
    have hinit : a 0 ≤ (1 - β) / (1 - 2 * β) * b :=
      initial_norm_bound (ν := ν) xStar hm hstar (p.mem_domain 0)
        (p.hessian_nondegenerate 0) hu p.initial_centering c
    rw [p.t_step 0,p.t_zero,zero_add]
    change head ≤ γ / a 0
    calc
      head = γ / ((1 - β) / (1 - 2 * β) * b) := by
        unfold head
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hg.le (ha 0) hinit
  have hstep (j : ℕ) (hj : 0 < p.t j) :
      p.t j * (1 + γ / q) ≤ p.t (j + 1) := by
    have hx := p.mem_domain j
    have hd := p.hessian_nondegenerate j
    have happ := p.centered hc hshort j
    rw [barrierPathFollowingResidualNorm,norm_eq_dual (ν := ν) hx] at happ
    have hl : a j ≤ q / p.t j := by
      unfold a barrierPathFollowingObjectiveNorm
      rw [norm_eq_dual (ν := ν) hx]
      exact dualLocalNorm_objectiveVector_le_add_sqrt_barrierParameter_div
        (ν := ν) (F := F) c hj (x := ⟨p.x j,hx⟩) hd happ
    rw [p.t_step,mul_add,mul_one]
    exact add_le_add le_rfl (calc
      p.t j * (γ / q) = γ / (q / p.t j) := by field_simp
      _ ≤ γ / a j := div_le_div_of_nonneg_left hg.le (ha j) hl)
  change head * (1 + γ / q) ^ (k - 1) ≤ _
  induction k, hk using Nat.le_induction with
  | base => simpa using hbase
  | succ j hj ih =>
    have he : j + 1 - 1 = j - 1 + 1 := by omega
    rw [he,pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans
      (hstep j (lt_of_lt_of_le (by positivity) ih))

end BarrierPathFollowingOrbit
