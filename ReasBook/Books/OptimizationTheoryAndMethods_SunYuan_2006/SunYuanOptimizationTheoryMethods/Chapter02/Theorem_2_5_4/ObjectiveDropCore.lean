/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_3
import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.AcceptanceRule
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: uniform continuity on the initial sublevel set yields a
closed-ball modulus with a non-strict distance bound. -/
lemma uniformContinuousOn_norm_sub_le_of_dist_le
    {x0 : E}
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f x0))
    {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ ⦃y z : E⦄,
      y ∈ initialSublevelSet f x0 →
      z ∈ initialSublevelSet f x0 →
      dist y z ≤ δ →
      ‖g y - g z‖ ≤ η := by
  -- Shrink the usual uniform-continuity radius so later arguments can use non-strict bounds.
  rcases (Metric.uniformContinuousOn_iff.mp h_gradUniform) η hη with ⟨δ, hδ_pos, hδ_spec⟩
  refine ⟨δ / 2, by positivity, ?_⟩
  intro y z hy hz hdist
  have hdist_lt : dist y z < δ := by
    linarith
  have hclose : dist (g y) (g z) < η := hδ_spec y hy z hz hdist_lt
  simpa [dist_eq_norm] using le_of_lt hclose

/-- Helper for Chapter02 Theorem 2.5.4: every nonstationary accepted step of a fixed-rule
inexact line search weakly decreases the objective value. -/
lemma inexactLineSearch_step_value_nonincrease
    (A : InexactLineSearchMethod f g)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    {k : ℕ}
    (hk : g (A k) ≠ 0) :
    f (A (k + 1)) ≤ f (A k) := by
  have hcontinue : A.ε < ‖g (A k)‖ := by
    have hnorm_pos : 0 < ‖g (A k)‖ := norm_pos_iff.mpr hk
    simpa [hε] using hnorm_pos
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hupdate : A (k + 1) = A k + A.α k • A.d k :=
    A.update k hcontinue
  rcases hRule with ⟨ρ, hρ, hstep⟩ | ⟨ρ, σ, hρσ, hstep⟩
  · rcases hstep k hk with ⟨hα, hUpper, _⟩
    rcases goldsteinParameters_iff.mp hρ with ⟨hρ_pos, _⟩
    have hUpper' :
        f (A (k + 1)) ≤
          f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) := by
      simpa [hupdate] using hUpper
    have hprod_neg :
        ρ * A.α k * inner ℝ (g (A k)) (A.d k) < 0 := by
      exact mul_neg_of_pos_of_neg (mul_pos hρ_pos hα) hdesc
    have h_rhs_lt :
        f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) < f (A k) := by
      simpa using add_lt_add_left hprod_neg (f (A k))
    exact le_of_lt (lt_of_le_of_lt hUpper' h_rhs_lt)
  · rcases hstep k hk with ⟨hα, hUpper, _⟩
    rcases wolfePowellParameters_iff.mp hρσ with ⟨hρ_pos, _, _⟩
    have hUpper' :
        f (A (k + 1)) ≤
          f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) := by
      simpa [hupdate] using hUpper
    have hprod_neg :
        ρ * A.α k * inner ℝ (g (A k)) (A.d k) < 0 := by
      exact mul_neg_of_pos_of_neg (mul_pos hρ_pos hα) hdesc
    have h_rhs_lt :
        f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) < f (A k) := by
      simpa using add_lt_add_left hprod_neg (f (A k))
    exact le_of_lt (lt_of_le_of_lt hUpper' h_rhs_lt)

/-- Helper for Chapter02 Theorem 2.5.4: once every iterate is nonstationary, the fixed-rule
decrease inequality keeps the whole run inside the initial sublevel set. -/
lemma inexactLineSearchIterates_mem_initialSublevelSet
    (A : InexactLineSearchMethod f g)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0) :
    ∀ k : ℕ, A k ∈ initialSublevelSet f A.x0 := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate lies in its own initial sublevel set.
      have hx0 : A.x0 ∈ initialSublevelSet f A.x0 :=
        mem_initialSublevelSet.mpr le_rfl
      simpa [A.x_zero] using hx0
  | succ k hk =>
      -- One accepted fixed-rule step preserves the initial-sublevel-set invariant.
      refine mem_initialSublevelSet.mpr ?_
      exact le_trans
        (inexactLineSearch_step_value_nonincrease A hε hRule (hgrad_ne k))
        (mem_initialSublevelSet.mp hk)

/-- Helper for Chapter02 Theorem 2.5.4: under the nonstationary branch, the accepted steps make
the objective sequence antitone. -/
lemma inexactLineSearch_objective_antitone
    (A : InexactLineSearchMethod f g)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0) :
    Antitone (fun k : ℕ ↦ f (A k)) := by
  -- Successive objective decreases are enough to build antitonicity on `ℕ`.
  refine antitone_nat_of_succ_le ?_
  intro k
  exact inexactLineSearch_step_value_nonincrease A hε hRule (hgrad_ne k)

/-- Helper for Chapter02 Theorem 2.5.4: once the fixed-rule objective sequence is antitone and
does not tend to `-∞`, its successive decreases tend to `0`. -/
lemma inexactLineSearch_drop_tendsto_zero_of_not_atBot
    (A : InexactLineSearchMethod f g)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (h_not_atBot : ¬ Tendsto (fun k : ℕ ↦ f (A k)) atTop atBot) :
    Tendsto (fun k : ℕ ↦ f (A k) - f (A (k + 1))) atTop (nhds 0) := by
  have hanti : Antitone (fun k : ℕ ↦ f (A k)) :=
    inexactLineSearch_objective_antitone A hε hRule hgrad_ne
  rcases tendsto_atTop_of_antitone hanti with hbot | ⟨l, hl⟩
  · exact False.elim (h_not_atBot hbot)
  · have hl_shift : Tendsto (fun k : ℕ ↦ f (A (k + 1))) atTop (nhds l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    -- Subtract the shifted limit from the original limit to isolate the successive drop.
    simpa using hl.sub hl_shift

end Theorem254
