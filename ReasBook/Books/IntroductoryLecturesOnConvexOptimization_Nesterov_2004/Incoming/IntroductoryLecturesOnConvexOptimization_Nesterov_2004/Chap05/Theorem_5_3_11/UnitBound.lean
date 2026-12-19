/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.UnitPath
import ReasLib.Optimization.InteriorPoint.ParameterGrowth

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace BarrierPathFollowingScheme

noncomputable section

namespace UnitPenaltyPath

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Set E} {ν : NNReal} {F : E → ℝ} {c : E}
  [hs : IsSelfConcordantBarrierOnWith D ν F]
  [hp : HasPositiveDefiniteHessianOn D F]
  [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]


def relativeIncrease (ν : NNReal) := gamma / (beta + Real.sqrt (ν : ℝ))

theorem beta_pos : 0 < beta := by norm_num [beta, pathFollowingCenteringBeta]
theorem beta_le : beta ≤ 1 / 4 := by norm_num [beta, pathFollowingCenteringBeta]
theorem gamma_le : 1 / 8 ≤ gamma := by
  norm_num [gamma, pathFollowingGammaRadius, pathFollowingCenteringBeta]

theorem rate_pos (ν : NNReal) : 0 < relativeIncrease ν :=
  div_pos short.gamma_pos (add_pos_of_pos_of_nonneg beta_pos (Real.sqrt_nonneg _))

theorem threshold_pos (ν : NNReal) {ε : ℝ} (he : 0 < ε) :
    0 < barrierPathFollowingStoppingThreshold ν beta ε := by
  have hb := beta_pos
  have h1 : 0 < 1 - beta := by linarith [beta_le]
  unfold barrierPathFollowingStoppingThreshold
  positivity

theorem size_estimates {A ε : ℝ} (hA : 1 ≤ A) (hν : (ν : ℝ) ≤ A) (he : 0 < ε) :
    1 + (relativeIncrease ν)⁻¹ ≤ 16 * Real.sqrt A ∧
    barrierPathFollowingStoppingThreshold ν beta ε ≤ 2 * A / ε := by
  have ha : 1 ≤ Real.sqrt A := by simpa using Real.sqrt_le_sqrt hA
  have hq := Real.sqrt_le_sqrt hν
  have hg := short.gamma_pos
  have hb := beta_pos
  have hv : Real.sqrt A ≤ A := by nlinarith [Real.sq_sqrt (show 0 ≤ A by linarith)]
  constructor
  · rw [relativeIncrease, inv_div]
    have h : (beta + Real.sqrt (ν : ℝ)) / gamma ≤ 15 * Real.sqrt A := by
      rw [div_le_iff₀ hg]
      linarith only [ha, hq, beta_le,
        mul_le_mul_of_nonneg_left gamma_le (Real.sqrt_nonneg A)]
    linarith
  · unfold barrierPathFollowingStoppingThreshold
    apply div_le_div_of_nonneg_right _ he.le
    have ht : (beta + Real.sqrt (ν : ℝ)) * beta / (1 - beta) ≤ A := by
      rw [div_le_iff₀ (by linarith [beta_le])]
      have hc : beta + Real.sqrt (ν : ℝ) ≤ 2 * A := by linarith [beta_le]
      linarith only [hA, mul_le_mul_of_nonneg_right hc hb.le,
        mul_le_mul_of_nonneg_left beta_le (show 0 ≤ A by linarith)]
    linarith

/-- A stopping point of an actual path, with the least index, complexity
and gap over the full closed feasible region. -/
structure Certificate (c : E) (F : E → ℝ) (D : Set E) (ν : NNReal) (ε : ℝ) where
  path : Path c F D
  count : ℕ
  first : ∀ k < count, (path.state k).t < barrierPathFollowingStoppingThreshold ν beta ε
  stop : barrierPathFollowingStoppingThreshold ν beta ε ≤ (path.state count).t
  budget : count ≤ ⌈(1 + (relativeIncrease ν)⁻¹) *
    Real.log (barrierPathFollowingStoppingThreshold ν beta ε)⌉₊
  gap : ∀ z ∈ closure D, inner ℝ c ((path.state count).x : E) ≤ inner ℝ c z + ε

variable {ε : ℝ}

def Certificate.point (p : Certificate c F D ν ε) : D := (p.path.state p.count).x

omit hs hp hcl in
theorem Certificate.small_bound (p : Certificate c F D ν ε) {A R : ℝ}
    (hA : 1 ≤ A) (hν : (ν : ℝ) ≤ A) (hR : A ≤ 3 * R)
    (he : 0 < ε) (he' : ε ≤ R / 2) :
    p.count ≤ ⌈64 * Real.sqrt A * Real.log (R / ε)⌉₊ := by
  obtain ⟨h1,h2⟩ := size_estimates hA hν he
  exact p.budget.trans (InteriorPoint.growth_budget_le hR he he' (rate_pos ν)
    (threshold_pos ν he) h1 h2)

omit hs hp hcl in
theorem Certificate.bound (p : Certificate c F D ν ε) {A : ℝ}
    (hA : 1 ≤ A) (hν : (ν : ℝ) ≤ A) (he : 0 < ε) :
    p.count ≤ ⌈16 * Real.sqrt A * Real.log (max 1 (2 * A / ε))⌉₊ := by
  obtain ⟨h1,h2⟩ := size_estimates hA hν he
  refine p.budget.trans (Nat.ceil_mono ?_)
  have hr := rate_pos ν
  exact (mul_le_mul_of_nonneg_left
    (Real.log_le_log (threshold_pos ν he) (h2.trans (le_max_right _ _)))
    (by positivity : 0 ≤ 1 + (relativeIncrease ν)⁻¹)).trans
    (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (le_max_left _ _)))

include hs in
omit hp hcl in
theorem Path.growth (p : Path c F D) (hc : c ≠ 0) (k : ℕ) :
    (p.state k).t * (1 + relativeIncrease ν) ≤ (p.state (k+1)).t := by
  let x := p.state k
  have hx : 0 < x.t := p.positive (ν := ν) hc k
  have ha := norm_pos (ν := ν) (F := F) x.x.2 x.hd hc
  have happ := x.centered
  rw [barrierPathFollowingResidualNorm, norm_eq_dual (ν := ν) x.x.2] at happ
  let q := beta + Real.sqrt (ν : ℝ)
  have hq : 0 < q := add_pos_of_pos_of_nonneg beta_pos (Real.sqrt_nonneg _)
  have hl : barrierPathFollowingObjectiveNorm F c x.x x.hd ≤ q / x.t := by
    unfold barrierPathFollowingObjectiveNorm
    rw [norm_eq_dual (ν := ν) x.x.2]
    exact dualLocalNorm_objectiveVector_le_add_sqrt_barrierParameter_div
      (ν := ν) (F := F) c hx (x := x.x) x.hd happ
  rw [(p.step k).1, mul_add, mul_one]
  refine add_le_add le_rfl ?_
  calc
    x.t * (gamma / q) = gamma / (q / x.t) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left short.gamma_pos.le ha hl

include hs hp hcl

theorem Path.certificate (p : Path c F D) (hc : c ≠ 0) (he : 0 < ε) :
    Nonempty (Certificate c F D ν ε) := by
  obtain ⟨N, hfirst, hstop, hcount⟩ := InteriorPoint.exists_first_crossing_of_growth
    (t := fun k => (p.state k).t) p.start (rate_pos ν) (p.growth (ν := ν) hc)
    (threshold_pos ν he)
  refine ⟨⟨p, N, hfirst, hstop, hcount, ?_⟩⟩
  intro z hz
  let x := p.state N
  have hx : 0 < x.t := p.positive (ν := ν) hc N
  let t : Set.Ici (0 : ℝ) := ⟨x.t, hx.le⟩
  obtain ⟨y, hy⟩ := minimizer_of_residual (ν := ν) (F := F) (c := c) (t := t)
    x.x.2 x.hd x.centered short.beta_lt_half
  have ha := x.centered
  rw [barrierPathFollowingResidualNorm, norm_eq_dual (ν := ν) x.x.2] at ha
  have hgap := pathFollowing_objectiveGap_le_epsilon_of_closurePoint
    (ν := ν) (F := F) c ⟨z, hz⟩ (fun i => (p.state i).t) (fun i => (p.state i).x)
    (fun i => (p.state i).x.2) (fun i => (p.state i).hd) N
    he short.beta_nonneg short.beta_lt_half t rfl hx y hy hstop ha
  exact (sub_le_iff_le_add'.mp hgap)

theorem exists_certificate (hc : c ≠ 0) (hD : D.Nonempty)
    (hb : BddBelow (centralPathPenaltyObjective c F 1 '' D)) (he : 0 < ε) :
    Nonempty (Certificate c F D ν ε) := by
  obtain ⟨p⟩ := exists_path (ν := ν) hc hD hb
  exact p.certificate hc he

end UnitPenaltyPath

end
