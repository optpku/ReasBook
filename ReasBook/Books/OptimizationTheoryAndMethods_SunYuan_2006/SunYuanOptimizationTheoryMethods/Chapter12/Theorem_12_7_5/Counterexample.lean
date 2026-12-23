/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Schedules

/-!
# Failures of Lemma 12.7.4 and Theorem 12.7.5

The positive iterates halve at every stage. The unit trial would instead
send `t` to `-t²`, meeting both trial-error tests. Its constraint error is
`t⁶`, so a penalty proportional to `t⁻¹²` rejects every such trial.
-/

noncomputable section

namespace AdaptivePowellYuan.Curve.Halving

open Example Filter Asymptotics

def a (k : ℕ) := 1 / (1 + t k)
def d (k : ℕ) := (1 + t k) * t k
def b (k i : ℕ) : ℝ := if i = 0 then 1 else a k / 2
def r (k : ℕ) : ℝ := 10 / t k ^ 12

theorem tp (k : ℕ) : 0 < t k := (t_bounds k).1
theorem tle (k : ℕ) : t k ≤ 1 := (t_bounds k).2
theorem tnext (k : ℕ) : t (k+1) = t k / 2 := by unfold t; rw [pow_succ]; ring
theorem tt : Tendsto t atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem rp (k : ℕ) : 0 < r k := by have := tp k; unfold r; positivity

theorem rm : Monotone r := by
  have hm : Antitone t := pow_right_anti₀ (by norm_num) (by norm_num)
  intro k l hkl
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (tp _) _)
    (pow_le_pow_left₀ (tp _).le (hm hkl) 12)

theorem alo (k : ℕ) : 1/2 ≤ a k :=
  div_le_div_of_nonneg_left zero_le_one (by have := tp k; positivity) (by linarith [tle k])

theorem ahi (k : ℕ) : a k ≤ 1 := by
  have := tp k
  rw [a,div_le_iff₀ (by positivity)]
  linarith

theorem ad (k : ℕ) : a k * d k = t k := by
  have := tp k
  unfold a d
  field_simp

theorem overshoot (k : ℕ) : t k - d k = -(t k ^ 2) := by unfold d; ring

theorem correction {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) :
    multiplier (square 0) (-(u^2)) * P (-(u^2)) ≤ 3 := by
  have he : multiplier (square 0) (-(u^2)) * P (-(u^2)) =
      3 * u^12 / (1 + 9 * u^8) := by
    simp only [multiplier,D,neg_neg,max_eq_left (sq_nonneg u),P,square,add_zero]
    ring
  rw [he,div_le_iff₀ (by positivity)]
  linarith only [pow_le_one₀ hu.le hv (n := 12),show 0 ≤ u^8 by positivity]

theorem fails (k : ℕ) : line (square 0) (t k) (d k) 1 <
    merit (square 0) (t k) (d k) 1 (r k) 1 := by
  have hp := tp k
  have hpen : r k / 2 * P (-(t k ^ 2)) ^ 2 = 5 := by
    simp only [r,P,neg_neg,max_eq_left (sq_nonneg _)]
    field_simp
    ring
  rw [merit,one_mul,overshoot,div_one,one_mul,hpen,line]
  have hc := correction hp (tle k)
  change (t k + 0)^2 / 2 + 1/4 * 1 * (-((t k + 0) * d k)) <
    (-(t k ^ 2) + 0)^2 / 2 - multiplier (square 0) (-(t k ^ 2)) * P (-(t k ^ 2)) + 5
  have hd : 0 < d k := by unfold d; positivity
  linarith only [hc,mul_pos hp hd,pow_le_one₀ hp.le (tle k) (n := 2),sq_nonneg (t k ^ 2)]

def trace (keep : Bool) : Trace (square 0) where
  x := t
  d := d
  a := a
  b := b
  s := fee keep r (fun _ => 1)
  last _ := 1
  xpos := tp
  xle k := (tle k).trans (by norm_num)
  dpos k := by have := tp k; unfold d; positivity
  dle k := by
    have hp := tp k
    have h := tle k
    unfold d
    nlinarith
  alo := alo
  ahi k := (ahi k).trans (by norm_num)
  grad k := by rw [ad]; exact add_zero _
  bpos k i := by
    unfold b
    split <;> linarith [alo k]
  spos := fee_pos keep rp _
  unit k := rfl
  next k i hi := by
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    change a k / 2 ∈ Set.Icc (1/4 * 1) (1/2 * 1)
    constructor <;> linarith [alo k,ahi k]
  step k := by
    change t (k+1) = t k - a k / 2 * d k
    rw [tnext]
    linarith only [ad k]
  accept k := by
    change (t (k+1) + 0)^2/2 ≤ (t k + 0)^2/2 + 1/4 * (a k/2) * (-((t k + 0) * d k))
    rw [tnext]
    linarith only [congrArg (fun z => z * t k) (ad k),sq_nonneg (t k)]
  reject k i hi := by
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    exact fails k

variable (keep : Bool)

theorem unit_step (k : ℕ) :
    (trace keep).run.sourceIterate k + (trace keep).run.sourceSearchDirection k =
      axis (-(t k ^ 2)) := by
  rw [Trace.source_x,Trace.source_d]
  change axis (t k) + axis (-d k) = _
  simpa [overshoot] using move (t k) (d k) 1

theorem rejected (k : ℕ) :
    (trace keep).run.sourceIterate (k+1) ≠
      (trace keep).run.sourceIterate k + (trace keep).run.sourceSearchDirection k := by
  rw [unit_step,Trace.source_x]
  intro he
  have h : t (k+1) = -(t k ^ 2) := congrArg (fun v : X => v 0) he
  linarith [tp (k+1),sq_nonneg (t k)]

theorem trial_ratio (k : ℕ) :
    trialStepErrorRatio (trace keep).run.sourceIterate (trace keep).run.sourceSearchDirection 0 k =
      t k := by
  have hp := tp k
  have hn : ‖axis (-(t k ^ 2))‖ = t k ^ 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
    rw [axis_norm_sq,neg_sq]
  rw [trialStepErrorRatio_apply,sub_zero,sub_zero,unit_step,hn,Trace.source_x]
  change t k ^ 2 / ‖axis (t k)‖ = _
  rw [Trace.norm_axis hp.le]
  field_simp

theorem actual_ratio (k : ℕ) :
    qErrorRatio (trace keep).run.sourceIterate 0 1 k = 1 / 2 := by
  have he (z : ℝ) : Real.rpow z 1 = z := Real.rpow_one z
  rw [qErrorRatio_apply,sub_zero,sub_zero,he,Trace.source_x,Trace.source_x]
  change ‖axis (t (k+1))‖ / ‖axis (t k)‖ = _
  rw [Trace.norm_axis (tp _).le,Trace.norm_axis (tp _).le,tnext]
  have := tp k
  field_simp

/-- Every trial-error denominator is nonzero, and the limit is a global
minimum. The entire sequence witnesses failure of the subsequence claim. -/
theorem counterexample :
    ∃ (Q : EqualityConstrainedProblem 2 1) (p : SmoothExactPenaltyMethod 2 1),
      Regular Q p ∧ InfiniteRun p ∧ Schedule keep p ∧
      ContDiff ℝ 2 Q.objective ∧ (∀ i, ContDiff ℝ 2 (Q.constraint i)) ∧
      (∃ y, Q.IsKKTPoint 0 y) ∧ (∀ w, Q.objective 0 ≤ Q.objective w) ∧
      Tendsto p.sourceIterate atTop (nhds 0) ∧ (∀ k, p.sourceIterate k ≠ 0) ∧
      HasSuperlinearlyConvergentStep p.sourceIterate p.sourceSearchDirection 0 ∧
      ((fun k => ‖p.sourceIterate k + p.sourceSearchDirection k - 0‖) =o[atTop]
        (fun k => ‖p.sourceIterate k - 0‖)) ∧
      (∀ k, p.sourceIterate (k+1) ≠ p.sourceIterate k + p.sourceSearchDirection k) ∧
      (∀ k, qErrorRatio p.sourceIterate 0 1 k = 1/2) ∧
      ¬ HasQSuperlinearConvergenceTo p.sourceIterate 0 := by
  let v := trace keep
  have ht : HasSuperlinearlyConvergentStep v.run.sourceIterate v.run.sourceSearchDirection 0 := by
    unfold HasSuperlinearlyConvergentStep
    rw [show trialStepErrorRatio v.run.sourceIterate v.run.sourceSearchDirection 0 = t from
      funext (trial_ratio keep)]
    exact tt
  refine ⟨_,v.run,v.regular,v.live,schedule v (r := r) rfl rm,(c2 _).1,(c2 _).2,
    (stationary_iff _).mpr rfl,?_,v.iterate_tends tt,positive_error v,ht,?_,
    rejected keep,actual_ratio keep,?_⟩
  · intro w
    simp [q,square]
    positivity
  · exact (hasSuperlinearlyConvergentStep_iff_isLittleO _ _ _
      (Eventually.of_forall fun k he => (positive_error v k he).elim)).mp ht
  · intro h
    have he : qErrorRatio v.run.sourceIterate 0 1 = fun _ => 1/2 := funext (actual_ratio keep)
    have hlim := h.ratio_tendsto
    rw [he] at hlim
    have ha : (1:ℝ)/2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at ha

end AdaptivePowellYuan.Curve.Halving
