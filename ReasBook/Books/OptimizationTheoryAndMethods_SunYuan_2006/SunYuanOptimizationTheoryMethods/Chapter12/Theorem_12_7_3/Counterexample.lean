/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Schedules

/-!
# Failures of (12.7.11) and Theorem 12.7.3

With `f(u,v) = (u+1)^2/2`, the model always proposes a unit displacement
to the left. Backtracking by thirds stops at the last feasible trial
before crossing the origin. The iterates converge to a nonstationary
feasible point, although the problem has a minimizer.
-/

noncomputable section

namespace AdaptivePowellYuan.Curve.Stall

open Example Filter

def b (i : ℕ) : ℝ := (1/3)^i
def x (k : ℕ) : ℝ := b k / 2
def r (k : ℕ) : ℝ := 256 / b (k+1)^5

theorem bp (k : ℕ) : 0 < b k := by unfold b; positivity
theorem bm : Antitone b := pow_right_anti₀ (by norm_num) (by norm_num)
theorem ble (k : ℕ) : b k ≤ 1 := by simpa [b] using bm (Nat.zero_le k)
theorem bnext (k : ℕ) : b (k+1) = b k / 3 := by unfold b; rw [pow_succ]; ring
theorem xp (k : ℕ) : 0 < x k := half_pos (bp _)
theorem xle (k : ℕ) : x k ≤ 1 := by unfold x; linarith [ble k]
theorem rp (k : ℕ) : 0 < r k := by have := bp (k+1); unfold r; positivity

theorem rm : Monotone r := by
  intro k l hkl
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (bp _) _)
    (pow_le_pow_left₀ (bp _).le (bm (Nat.succ_le_succ hkl)) 5)

theorem xt : Tendsto x atTop (nhds 0) := by
  have h : Tendsto b atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  change Tendsto (fun k => b k / 2) atTop (nhds 0)
  simpa using h.div_const 2

theorem penalty {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) {w : ℝ} (hw : w ≤ v/2) :
    2*v ≤ 256/u^5/2 * P (w-v)^2 := by
  have hv := hu.trans_le huv
  have h : v/2 ≤ max (-(w-v)) 0 := le_trans (by linarith) (le_max_left _ _)
  have h1 := pow_le_pow_left₀ (half_pos hv).le h 6
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le huv 5) hv.le
  unfold P
  field_simp
  linarith only [h1,h2]

theorem fails (k i : ℕ) (hi : i < k+1) :
    line (square 1) (x k) 1 (b i) <
      merit (square 1) (x k) 1 (b i) (r k) (b i) := by
  have h := bm (show i ≤ k by omega)
  have hpen : 2 * b i ≤ r k / 2 * P (x k - b i)^2 :=
    penalty (bp _) (bm hi.le) (div_le_div_of_nonneg_right h (by norm_num))
  have hg : 0 ≤ (square 1).G (x k - b i) := by
    change 0 ≤ x k - b i + 1
    linarith [xp k,ble i]
  have hlam : multiplier (square 1) (x k - b i) ≤ 0 := by
    unfold multiplier
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hg
  have hc := mul_nonpos_of_nonpos_of_nonneg hlam
    (show 0 ≤ P (x k - b i) by unfold P; positivity)
  simp only [merit,line,mul_one,div_self (bp i).ne',one_mul]
  change (x k + 1)^2 / 2 + 1/4 * b i * (-(x k + 1)) <
    (x k - b i + 1)^2 / 2 - multiplier (square 1) (x k - b i) * P (x k - b i) +
      r k / 2 * P (x k - b i)^2
  linarith only [hpen,hc,bp i,sq_nonneg (b i),
    mul_le_mul_of_nonneg_left (xle k) (bp i).le]

def trace (keep : Bool) : Trace (square 1) where
  x := x
  d _ := 1
  a k := x k + 1
  b _ := b
  s := fee keep r Nat.succ
  last := Nat.succ
  xpos := xp
  xle k := (xle k).trans (by norm_num)
  dpos _ := zero_lt_one
  dle _ := by norm_num
  alo k := by linarith [xp k]
  ahi k := by linarith [xle k]
  grad k := (mul_one _).symm
  bpos _ := bp
  spos := fee_pos keep rp _
  unit _ := by simp [b]
  next _ i _ := by rw [bnext]; constructor <;> linarith [bp i]
  step k := by simp only [x,bnext,Nat.succ_eq_add_one]; ring
  accept k := by
    simp only [x,Nat.succ_eq_add_one,bnext,line,square]
    linarith only [bp k,sq_nonneg (b k)]
  reject k i hi := by
    rw [fee,if_pos hi]
    exact fails k i hi

theorem unit_norm (keep : Bool) (k : ℕ) : ‖(trace keep).run.sourceSearchDirection k‖ = 1 := by
  rw [Trace.source_d]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [axis_norm_sq,neg_sq]
  rfl

/-- A full execution under the printed hypotheses, with nonvanishing
directions and a non-KKT accumulation point. Both options for the
penalties work, including constant accepted penalties. -/
theorem counterexample (keep : Bool) :
    ∃ (Q : EqualityConstrainedProblem 2 1) (p : SmoothExactPenaltyMethod 2 1),
      Regular Q p ∧ InfiniteRun p ∧ Schedule keep p ∧
      ContDiff ℝ 2 Q.objective ∧ (∀ i, ContDiff ℝ 2 (Q.constraint i)) ∧
      (∃ z, z ∈ Q.feasibleSet ∧ ∀ w, Q.objective z ≤ Q.objective w) ∧
      (∀ k, ‖p.sourceSearchDirection k‖ = 1) ∧
      ¬ Tendsto (fun k => ‖p.sourceSearchDirection k‖) atTop (nhds 0) ∧
      Tendsto p.sourceIterate atTop (nhds 0) ∧ GeneratedCluster p 0 ∧
      0 ∈ Q.feasibleSet ∧ ¬ ∃ y, Q.IsKKTPoint 0 y := by
  let v := trace keep
  refine ⟨_,v.run,v.regular,v.live,schedule v (r := r) rfl rm,
    (c2 _).1,(c2 _).2,minimizes 1,unit_norm keep,?_,v.iterate_tends xt,cluster v xt,?_,?_⟩
  · intro h
    have he : (fun k => ‖v.run.sourceSearchDirection k‖) = fun _ => 1 :=
      funext (unit_norm keep)
    rw [he] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · simp [q,P]
  · rw [stationary_iff]
    exact one_ne_zero

end AdaptivePowellYuan.Curve.Stall
