/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Backtracking
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_7_5.Adaptive

/-!
# Two choices allowed by (12.7.7)

The objectives are nonnegative quadratics. A large positive penalty
can be used only on rejected trials (all accepted penalties are one),
or throughout the stage (nondecreasing across all live trials).
-/

noncomputable section

namespace AdaptivePowellYuan.Curve

open Example Filter

def square (c : ℝ) : Cost where
  F u := (u+c)^2/2
  G u := u+c
  deriv u := by
    convert! ((((hasDerivAt_id' u).add_const c).pow 2).div_const 2) using 1
    norm_num
  smooth := by fun_prop

theorem stationary_iff (c : ℝ) : (∃ y, (q (square c)).IsKKTPoint 0 y) ↔ c = 0 := by
  have hl (y : V) : gradient (fun z => (q (square c)).lagrangian z y) 0 =
      axis c - y 0 • e := by
    have h := ((grad_obj (square c) 0).sub ((grad_con (square c) 0 0).const_mul (y 0))).gradient
    simpa [EqualityConstrainedProblem.lagrangian,Fin.sum_univ_one,normal,D,square,e] using h
  constructor
  · rintro ⟨y,hy⟩
    have h := hy.stationarity
    rw [hl] at h
    simpa using congrArg (fun x : X => x 0) h
  · rintro rfl
    refine ⟨0,?_,?_⟩
    · simp [q,P]
    · rw [hl]
      ext i
      fin_cases i <;> simp

theorem minimizes (c : ℝ) : ∃ z, z ∈ (q (square c)).feasibleSet ∧
    ∀ w, (q (square c)).objective z ≤ (q (square c)).objective w := by
  refine ⟨!₂[-c,-P (-c)],?_,fun w => ?_⟩
  · simp [q]
  · simp [q,square]
    positivity

def fee (keep : Bool) (r : ℕ → ℝ) (last : ℕ → ℕ) (k i : ℕ) : ℝ :=
  if i < last k then r k else if keep then r k else 1

theorem fee_pos (keep : Bool) {r : ℕ → ℝ} (hp : ∀ k, 0 < r k) (last : ℕ → ℕ) (k i : ℕ) :
    0 < fee keep r last k i := by
  unfold fee
  split_ifs <;> first | exact hp k | exact zero_lt_one

/-- When `keep` is false only rejected trials can have large penalties.
When it is true, even requiring monotonicity across stages and constancy
within each line search does not repair the convergence claims. -/
def Schedule (keep : Bool) (p : SmoothExactPenaltyMethod 2 1) :=
  (∀ k i, 0 < p.sigma k i) ∧
    (if keep then ∀ k i, p.sigmaStart k ≤ p.sigma k i ∧ p.sigma k i = p.acceptedPenaltyParameter k
    else ∀ k, p.sigmaStart k = 1 ∧ p.acceptedPenaltyParameter k = 1)

theorem schedule {f : Cost} (u : Trace f) {keep : Bool} {r : ℕ → ℝ}
    (hs : u.s = fee keep r u.last) (hm : Monotone r) : Schedule keep u.run := by
  refine ⟨u.spos,?_⟩
  cases keep
  · change ∀ k, u.s (k-1) (u.last (k-1)) = 1 ∧ u.s k (u.last k) = 1
    simp [hs,fee]
  · change ∀ k i, u.s (k-1) (u.last (k-1)) ≤ u.s k i ∧ u.s k i = u.s k (u.last k)
    intro k i
    simpa [hs,fee] using hm (Nat.sub_le k 1)

theorem cluster {f : Cost} (u : Trace f) (h : Tendsto u.x atTop (nhds 0)) :
    GeneratedCluster u.run 0 := by
  refine ⟨id,strictMono_id,fun _ j hj _ => u.live j hj,?_⟩
  have hx : u.run.sourceIterate = u.run.iterate := funext u.source_x
  have ht := u.iterate_tends h
  rw [hx] at ht
  exact (tendsto_add_atTop_iff_nat 1).mpr ht

theorem positive_error {f : Cost} (u : Trace f) (k : ℕ) : u.run.sourceIterate k ≠ 0 := by
  rw [u.source_x]
  intro he
  exact (u.xpos k).ne' (congrArg (fun v : X => v 0) he)

end AdaptivePowellYuan.Curve
