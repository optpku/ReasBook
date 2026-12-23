/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_10.Optimal

/-! # An executed sequence of boundary steps for Algorithm 14.7.1 -/

noncomputable section

namespace SunYuan1410

structure Stage where
  x : ℝ
  y : ℝ
  r : ℝ
  w : V
  u : ℝ
  v : ℝ

def Stage.point (s : Stage) := pt s.x s.y
def Stage.dir (s : Stage) := pt s.u s.v
def Stage.pred (s : Stage) (b : ℝ) :=
  val b s.x (s.y^2) - model b s.x s.y (coeff b s.w) s.u s.v
def Stage.actual (s : Stage) (b : ℝ) :=
  val b s.x (s.y^2) - val b (s.x+s.u) ((s.y+s.v)^2)
def Stage.ratio (s : Stage) (b : ℝ) := s.actual b / s.pred b

def newRadius (r t : ℝ) := if t < 1/4 then r/4 else if 3/4 < t then 2*r else r

/-- A boundary-step certificate includes the global minimum on the entire
box. The multiplier conditions are separate, as the model need not be convex. -/
structure Step (b : ℝ) (s t : Stage) : Prop where
  pos : 0 < s.r
  horizontal : |s.u| ≤ s.r
  vertical : |s.v| = s.r
  optimal : ∀ u v, |u| ≤ s.r → |v| ≤ s.r →
    model b s.x s.y (coeff b s.w) s.u s.v ≤ model b s.x s.y (coeff b s.w) u v
  decrease : 0 < s.pred b
  radius : t.r = newRadius s.r (s.ratio b)
  accept : 0 < s.ratio b → t.x = s.x+s.u ∧ t.y = s.y+s.v ∧
    KKT b s.x s.y (coeff b s.w) s.r s.u s.v t.w
  reject : s.ratio b ≤ 0 → t.x = s.x ∧ t.y = s.y ∧ t.w = s.w

variable {b : ℝ} {s t : Stage}

theorem Step.boundary (h : Step b s t) : linftyNorm s.dir.ofLp = s.r := by
  rw [box]
  exact (congrArg (max |s.u|) h.vertical).trans (max_eq_right h.horizontal)

theorem Step.solve (h : Step b s t) :
    IsCompositeNonsmoothTrustRegionSolution linftyNorm (problem b) s.point
      (quad (coeff b s.w)) s.r s.dir := by
  rw [isCompositeNonsmoothTrustRegionSolution_iff]
  refine ⟨h.boundary.le, fun d hd => ?_⟩
  rw [box, max_le_iff] at hd
  rw [Stage.point, model_eq, model_eq]
  exact h.optimal _ _ hd.1 hd.2

/-- Every scalar record with certified consecutive steps gives a run at
zero tolerance. Iterates and directions use book indices starting at one,
and the stored multiplier starts at index zero. -/
theorem run_of_steps (s : ℕ → Stage) (h : ∀ i, Step b (s i) (s (i+1)))
    {δ : ℝ} (hx : (s 0).point = exercise1410InitialPoint δ)
    (hr : (s 0).r = exercise1410InitialRadius δ) :
    ∃ run : Exercise1410Run (2*b) δ,
      run.toMethod.epsilon = 0 ∧
      run.toMethod.initialMultiplier = (s 0).w ∧
      (∀ i, run.toMethod (i+1) = (s i).point) ∧
      (∀ i, run.toMethod.trustRegionRadius (i+1) = (s i).r) ∧
      (∀ k, 1 ≤ k → run.toMethod.continuesAt k) := by
  let x := fun k : ℕ => (s (k-1)).point
  let d := fun k : ℕ => (s (k-1)).dir
  let w := fun k : ℕ => (s k).w
  let R := fun k : ℕ => (s (k-1)).r
  have hpred (k : ℕ) :
      trustRegionPredictedReduction (CompositeNonsmoothTrustRegion.modelAt (problem b) x w k)
        (d k) = (s (k-1)).pred b := by
    rw [trustRegionPredictedReduction, CompositeNonsmoothTrustRegion.modelAt, hessian_formula]
    unfold x Stage.point
    rw [model_eq, model_eq]
    simp only [PiLp.zero_apply, model_zero]
    rfl
  have hratio (k : ℕ) :
      CompositeNonsmoothTrustRegion.reductionRatioAt (problem b) x w d k =
        (s (k-1)).ratio b := by
    unfold CompositeNonsmoothTrustRegion.reductionRatioAt
    rw [← trustRegionPredictedReduction, hpred, CompositeNonsmoothTrustRegion.trialPoint]
    unfold x d Stage.point Stage.dir
    rw [pt_add, objective_eq, objective_eq]
    rfl
  let m : CompositeNonsmoothTrustRegionMethod 2 2 linftyNorm :=
    { problem := problem b
      componentContDiff := by
        intro i
        fin_cases i
        · exact exercise1410FirstBranch_contDiff
        · exact exercise1410SecondBranch_contDiff _
      initialPoint := (s 0).point
      initialMultiplier := (s 0).w
      initialRadius := (s 0).r
      epsilon := 0
      iterate := x
      multiplier := w
      direction := d
      trustRegionRadius := R
      initialRadius_pos := (h 0).pos
      epsilon_nonneg := le_rfl
      iterate_one := rfl
      multiplier_zero := rfl
      trustRegionRadius_one := rfl
      direction_subproblem_solution := by
        intro k _
        rw [hessian_formula]
        exact (h (k-1)).solve
      predictedReduction_pos := by
        intro k _ _
        rw [hpred]
        exact (h _).decrease
      trustRegionRadius_succ := by
        rintro (_ | j) hk _
        · omega
        rw [hratio]
        change (s (j+1)).r = if (s j).ratio b < 1/4 then linftyNorm (s j).dir.ofLp / 4
          else if 3/4 < (s j).ratio b ∧ linftyNorm (s j).dir.ofLp = (s j).r then
            2 * (s j).r else (s j).r
        simpa only [(h j).boundary, and_true, newRadius] using (h j).radius
      iterate_succ_of_positive_ratio := by
        rintro (_ | j) hk _ hp
        · omega
        rw [hratio] at hp
        obtain ⟨hx', hy', -⟩ := (h j).accept hp
        change (s (j+1)).point = (s j).point + (s j).dir
        rw [Stage.point, Stage.point, Stage.dir, hx', hy', pt_add]
      multiplier_of_positive_ratio := by
        rintro (_ | j) hk _ hp
        · omega
        rw [hratio] at hp
        rw [hessian_formula]
        exact ((h j).accept hp).2.2
      iterate_succ_of_nonpositive_ratio := by
        rintro (_ | j) hk _ hp
        · omega
        rw [hratio] at hp
        obtain ⟨hx', hy', -⟩ := (h j).reject hp
        change (s (j+1)).point = (s j).point
        rw [Stage.point, Stage.point, hx', hy']
      multiplier_of_nonpositive_ratio := by
        rintro (_ | j) hk _ hp
        · omega
        rw [hratio] at hp
        exact ((h j).reject hp).2.2 }
  refine ⟨⟨m, rfl, hx, hr⟩, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro k _
  change 0 < linftyNorm (s (k-1)).dir.ofLp
  rw [(h _).boundary]
  exact (h _).pos

end SunYuan1410
