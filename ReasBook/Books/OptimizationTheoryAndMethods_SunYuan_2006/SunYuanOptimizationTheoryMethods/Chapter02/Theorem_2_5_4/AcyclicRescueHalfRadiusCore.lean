/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_3
import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.FirstBadTimeEndpointBridgeCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.FirstBadTimeCore
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

namespace Theorem254Acyclic





/-- A gradient-vector witness for `f` at the ray point `x + t • d` differentiates the
line-search objective `α ↦ f (x + α • d)` with derivative `⟪g0, d⟫`. -/
theorem HasGradientVectorAt.deriv_lineSearchObjective_apply
    {x d g0 : E} {t : ℝ}
    (hGrad : HasGradientVectorAt f g0 (x + t • d)) :
    deriv (LineSearch.profile f x d) t = inner ℝ g0 d := by
  -- Differentiate the affine search ray and compose it with the recorded Fréchet derivative.
  change deriv (f ∘ fun s : ℝ ↦ x + s • d) t = inner ℝ g0 d
  have hRay : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  simpa [InnerProductSpace.toDualMap_apply_apply] using
    (hGrad.hasFDerivAt.comp_hasDerivAt t hRay).deriv

/-- Helper for Chapter02 Theorem 2.5.4: differentiability of the line-search objective at the
base point makes the right secant quotient converge to the base directional derivative. -/
lemma lineSearchObjective_secantQuotient_tendsto_baseDeriv_right
    {x u : E}
    (hGrad : HasGradientVectorAt f (g x) x) :
    Tendsto
      (fun t : ℝ ↦ ((f (x + t • u) - f x) / t))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (inner ℝ (g x) u)) := by
  have hLine : HasDerivAt (LineSearch.profile f x u) (inner ℝ (g x) u) 0 := by
    -- Differentiate the scalar search profile directly at the base point `x`.
    change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • u) (inner ℝ (g x) u) 0
    have hRay : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 := by
      simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
    have hGradAt :
        HasFDerivAt f (InnerProductSpace.toDualMap ℝ E (g x)) (x + (0 : ℝ) • u) := by
      simpa [zero_smul] using hGrad.hasFDerivAt
    simpa [InnerProductSpace.toDualMap_apply_apply, zero_smul] using
      hGradAt.comp_hasDerivAt 0 hRay
  -- Rewrite the generic slope limit into the chapter's secant-quotient normal form.
  simpa [LineSearch.profile_apply, LineSearch.profile_zero, div_eq_mul_inv, sub_eq_add_neg,
    mul_comm, mul_left_comm, mul_assoc] using hLine.tendsto_slope_zero_right

/-- Helper for Chapter02 Theorem 2.5.4: if `x` carries the gradient vector `g0` and
`⟪g0, d⟫ < 0`, then the line-search objective strictly decreases along sufficiently small
positive steps in the direction `d`. -/
lemma gradientVectorNeg_inner_existsLocalDecrease_lineSearchObjective
    {x d g0 : E}
    (hGrad : HasGradientVectorAt f g0 x)
    (hneg : inner ℝ g0 d < 0) :
    ∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ →
      LineSearch.profile f x d α < LineSearch.profile f x d 0 := by
  let φ : ℝ → ℝ := fun α ↦ LineSearch.profile f x d α - LineSearch.profile f x d 0
  have hLine : HasDerivAt (LineSearch.profile f x d) (inner ℝ g0 d) 0 := by
    -- Differentiate the search ray directly at the base point `x`.
    change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • d) (inner ℝ g0 d) 0
    have hRay : HasDerivAt (fun s : ℝ ↦ x + s • d) d 0 := by
      simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
    have hGradAt : HasFDerivAt f (InnerProductSpace.toDualMap ℝ E g0) (x + (0 : ℝ) • d) := by
      simpa [zero_smul] using hGrad.hasFDerivAt
    simpa [InnerProductSpace.toDualMap_apply_apply, zero_smul]
      using hGradAt.comp_hasDerivAt 0 hRay
  have hφ : HasDerivAt φ (inner ℝ g0 d) 0 := by
    simpa [φ] using hLine.sub_const (LineSearch.profile f x d 0)
  have hφ0 : φ 0 = 0 := by
    simp [φ, LineSearch.profile_zero]
  rcases exists_posInterval_lt_zero_of_hasDerivAt_neg_zero hφ hneg hφ0 with ⟨δ, hδ, hlt⟩
  refine ⟨δ, hδ, ?_⟩
  intro α hα hαδ
  -- Reinterpret the negativity of the scalar slice as strict objective decrease.
  simpa [φ, sub_lt_iff_lt_add] using hlt α hα hαδ

/-- Helper for Chapter02 Theorem 2.5.4: a positive real sequence converging to `0` also converges
to the right-neighborhood filter `𝓝[>] 0`. -/
lemma positiveAcceptedSteps_tendsto_nhdsGT_zero
    {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (nhds (0 : ℝ)))
    (hβ_pos : ∀ n : ℕ, 0 < β n) :
    Tendsto β atTop (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
  -- Record the usual convergence together with eventual positivity in the within-filter form.
  exact tendsto_nhdsWithin_iff.mpr ⟨hβ, Filter.Eventually.of_forall hβ_pos⟩



section


namespace InexactLineSearchMethod

/-- Reusable fixed-parameter Step-3 bridge for Chapter02 Theorem 2.5.4: every
nonstationary iterate of the run `A` uses one fixed Goldstein parameter `ρ`
throughout, or one fixed Wolfe-Powell parameter pair `ρ, σ` throughout. This
rules out per-step parameter drift and branch switching, matching the theorem's
source hypothesis in the same explicit Step-3 form used by nearby Chapter 2 and
Chapter 3 consumers. -/
def FixedAcceptanceRule (A : InexactLineSearchMethod f g) : Prop :=
  (∃ ρ : ℝ,
      GoldsteinParameters ρ ∧
        ∀ k : ℕ, g (A k) ≠ 0 →
          0 < A.α k ∧
            f (A k + A.α k • A.d k) ≤
              f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
            f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
              f (A k + A.α k • A.d k)) ∨
    (∃ ρ σ : ℝ,
      WolfePowellParameters ρ σ ∧
        ∀ k : ℕ, g (A k) ≠ 0 →
          0 < A.α k ∧
            f (A k + A.α k • A.d k) ≤
              f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
            σ * inner ℝ (g (A k)) (A.d k) ≤
              inner ℝ (g (A (k + 1))) (A.d k))

/-- A run satisfies the fixed Goldstein-rule branch when one admissible parameter
`ρ` works at every nonstationary iterate. -/
theorem fixedAcceptanceRule_goldstein
    {A : InexactLineSearchMethod f g}
    (ρ : ℝ)
    (hρ : GoldsteinParameters ρ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k)) :
    FixedAcceptanceRule A :=
  Or.inl ⟨ρ, hρ, hstep⟩

/-- A run satisfies the fixed Wolfe-Powell branch when one admissible parameter
pair `ρ, σ` works at every nonstationary iterate. -/
theorem fixedAcceptanceRule_wolfePowell
    {A : InexactLineSearchMethod f g}
    (ρ σ : ℝ)
    (hρσ : WolfePowellParameters ρ σ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          σ * inner ℝ (g (A k)) (A.d k) ≤
            inner ℝ (g (A (k + 1))) (A.d k)) :
    FixedAcceptanceRule A :=
  Or.inr ⟨ρ, σ, hρσ, hstep⟩

/-- A fixed-rule witness projects back to the canonical per-step Step-3 acceptance
owner of Chapter02 Algorithm 2.5.3. -/
theorem FixedAcceptanceRule.acceptance
    {A : InexactLineSearchMethod f g}
    (hRule : FixedAcceptanceRule A) :
    ∀ k : ℕ, g (A k) ≠ 0 →
      InexactLineSearchAcceptance
        f
        (A k)
        (g (A k))
        (g (A (k + 1)))
        (A.d k)
        (A.α k) := by
  intro k hk
  rcases hRule with ⟨ρ, hρ, hstep⟩ | ⟨ρ, σ, hρσ, hstep⟩
  · rcases hstep k hk with ⟨hα, hUpper, hLower⟩
    refine Or.inl ⟨ρ, LineSearch.Goldstein.IsAcceptable.iff.mpr ?_⟩
    refine ⟨hρ, hα, ?_, ?_⟩
    · simpa [LineSearch.profile_apply, LineSearch.profile_zero] using hUpper
    · simpa [LineSearch.profile_apply, LineSearch.profile_zero] using hLower
  · rcases hstep k hk with ⟨hα, hDecrease, hCurvature⟩
    refine Or.inr ⟨ρ, σ, hρσ, hα, ?_, hCurvature⟩
    simpa [LineSearch.profile_apply, LineSearch.profile_zero] using hDecrease

end InexactLineSearchMethod

end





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





/-- Helper for Chapter02 Theorem 2.5.4: the angle condition bounds the directional derivative
away from `0` once the gradient norm has a positive lower bound. -/
lemma le_neg_inner_div_norm_of_angle_le
    {u v : E} {μ ε : ℝ}
    (hε : ε ≤ ‖u‖)
    (hv : v ≠ 0)
    (hμ : 0 < μ)
    (hangle : InnerProductGeometry.angle v (-u) ≤ Real.pi / 2 - μ) :
    ε * Real.sin μ ≤ -(inner ℝ u v / ‖v‖) := by
  have hangle_nonneg : 0 ≤ InnerProductGeometry.angle v (-u) :=
    InnerProductGeometry.angle_nonneg _ _
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hcos_lower :
      Real.sin μ ≤ Real.cos (InnerProductGeometry.angle v (-u)) := by
    have hcos :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        hangle_nonneg
        (by linarith [Real.pi_pos])
        hangle
    simpa [Real.cos_pi_div_two_sub] using hcos
  have hmul_cos_lower :
      ‖u‖ * Real.sin μ ≤ ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) :=
    mul_le_mul_of_nonneg_left hcos_lower (norm_nonneg _)
  calc
    ε * Real.sin μ ≤ ‖u‖ * Real.sin μ := by
      exact mul_le_mul_of_nonneg_right hε (le_of_lt hsin_pos)
    _ ≤ ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) := hmul_cos_lower
    _ = -(inner ℝ u v / ‖v‖) := by
      have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hrewrite :
          ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) = (-inner ℝ u v) / ‖v‖ := by
        apply (eq_div_iff hv_norm_ne).2
        calc
          (‖u‖ * Real.cos (InnerProductGeometry.angle v (-u))) * ‖v‖
              = Real.cos (InnerProductGeometry.angle v (-u)) * (‖v‖ * ‖u‖) := by ring
          _ = inner ℝ v (-u) := by
            simpa using (InnerProductGeometry.cos_angle_mul_norm_mul_norm v (-u))
          _ = -inner ℝ u v := by simp [real_inner_comm]
      simpa [neg_div] using hrewrite

/-- Helper for Chapter02 Theorem 2.5.4: the Wolfe curvature inequality controls the
gradient-difference norm from below by the normalized directional derivative gap. -/
lemma wolfePowellCurvature_difference_norm_lower_bound
    {u v s : E} {σ : ℝ}
    (hcurv : σ * inner ℝ u s ≤ inner ℝ v s)
    (hdesc : inner ℝ u s < 0) :
    (1 - σ) * (-(inner ℝ u s / ‖s‖)) ≤ ‖v - u‖ := by
  have hs_pos : 0 < ‖s‖ := by
    refine norm_pos_iff.2 ?_
    intro hs_zero
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hs_zero] using hdesc
  let a : ℝ := inner ℝ u s
  let b : ℝ := inner ℝ v s
  let diff : E := v - u
  have hgap' :
      (1 - σ) * (-a) ≤ b - a := by
    refine (le_sub_iff_add_le).2 ?_
    calc
      (1 - σ) * (-a) + a = σ * a := by
        dsimp [a]
        ring
      _ ≤ b := hcurv
  have hgap :
      (1 - σ) * (-a) ≤ inner ℝ diff s := by
    simpa [diff, a, b, inner_sub_left] using hgap'
  have hnorm_bound :
      (1 - σ) * (-a) ≤ ‖diff‖ * ‖s‖ :=
    le_trans hgap (real_inner_le_norm diff s)
  calc
    (1 - σ) * (-(inner ℝ u s / ‖s‖)) = (1 - σ) * ((-a) / ‖s‖) := by
      rw [show inner ℝ u s = a by rfl, neg_div]
    _ = ((1 - σ) * (-a)) / ‖s‖ := by rw [mul_div_assoc]
    _ ≤ (‖diff‖ * ‖s‖) / ‖s‖ := by
      exact div_le_div_of_nonneg_right hnorm_bound (le_of_lt hs_pos)
    _ = ‖diff‖ := by rw [mul_div_assoc, div_self hs_pos.ne', mul_one]
    _ = ‖v - u‖ := by rfl






/-- Helper for Chapter02 Theorem 2.5.4: once the fixed-rule iterate sequence stays in the
initial sublevel set, each normalized search ray has a positive initial prefix that already
remains inside that same set. -/
lemma goldsteinNormalizedRayHasInitialGoodPrefix
    (A : InexactLineSearchMethod f g)
    (αbar : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_pos : 0 < αbar) :
    ∀ k : ℕ,
      ∃ δ > 0, δ ≤ αbar ∧
        ∀ s ∈ Set.Icc (0 : ℝ) δ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro k
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hdk_ne : A.d k ≠ 0 := by
    intro hdk
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hdk] using hdesc
  have hu_desc : inner ℝ (g (A k)) u < 0 := by
    -- Positive rescaling preserves the sign of the directional derivative.
    dsimp [u]
    rw [inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hdk_ne)) hdesc
  have hGradAt : HasGradientVectorAt f (g (A k)) (A k) :=
    h_hasGradient (A k) (hmem k)
  rcases gradientVectorNeg_inner_existsLocalDecrease_lineSearchObjective hGradAt hu_desc with
    ⟨ρ, hρ_pos, hρ_drop⟩
  refine ⟨min (ρ / 2) αbar, by positivity, min_le_right _ _, ?_⟩
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simpa [u] using hmem k
  · have hs_lt_ρ : s < ρ := by
      calc
        s ≤ min (ρ / 2) αbar := hs.2
        _ ≤ ρ / 2 := min_le_left _ _
        _ < ρ := by linarith
    have hs_drop :
        LineSearch.profile f (A k) u s <
          LineSearch.profile f (A k) u 0 :=
      hρ_drop s hs_pos hs_lt_ρ
    -- Strict decrease from the current iterate keeps the whole seeded prefix below `f A.x0`.
    rw [mem_initialSublevelSet]
    have hk_mem : f (A k) ≤ f A.x0 := by
      simpa [mem_initialSublevelSet] using hmem k
    have hk_mem0 : LineSearch.profile f (A k) u 0 ≤ f A.x0 := by
      simpa [LineSearch.profile_zero] using hk_mem
    simpa [u, LineSearch.profile_apply, LineSearch.profile_zero] using
      le_of_lt (lt_of_lt_of_le hs_drop hk_mem0)

/-- Helper for Chapter02 Theorem 2.5.4: on any already-good normalized Goldstein ray point, the
scalar ray derivative stays uniformly below the source half-gap `-((ε * sin μ) / 2)`. -/
lemma goldsteinNormalizedRayDerivLeNegHalfGap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + t • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t ≤
      -((ε * Real.sin μ) / 2) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let y : E := A k + t • u
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hdk_ne : A.d k ≠ 0 := by
    intro hdk
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hdk] using hdesc
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hdk_ne))]
    field_simp [norm_ne_zero_iff.mpr hdk_ne]
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hdist_le : dist (A k) y ≤ αbar := by
    calc
      dist (A k) y = ‖t • u‖ := by
        simp [y, dist_eq_norm, sub_eq_add_neg, u, add_comm]
      _ = |t| * ‖u‖ := norm_smul t u
      _ = t := by
        rw [hu_norm, abs_of_nonneg ht.1]
        simp
      _ ≤ αbar := ht.2
  have h_grad_close :
      ‖g y - g (A k)‖ ≤ (ε * Real.sin μ) / 2 :=
    hαbar_spec hy (hmem k) (by simpa [y, dist_comm] using hdist_le)
  have hbase_u :
      inner ℝ (g (A k)) u ≤ -(ε * Real.sin μ) := by
    have hbase_dir :
        ε * Real.sin μ ≤ -(inner ℝ (g (A k)) (A.d k) / ‖A.d k‖) := by
      exact le_neg_inner_div_norm_of_angle_le
        hkε
        hdk_ne
        hμ
        (h_angle k (hgrad_ne k))
    have hrewrite :
        inner ℝ (g (A k)) u = inner ℝ (g (A k)) (A.d k) / ‖A.d k‖ := by
      dsimp [u]
      rw [inner_smul_right, div_eq_mul_inv, mul_comm]
    have hbase_u' : ε * Real.sin μ ≤ -inner ℝ (g (A k)) u := by
      simpa [hrewrite] using hbase_dir
    linarith
  have hGradAt : HasGradientVectorAt f (g y) y := h_hasGradient y hy
  have hderiv :
      deriv (LineSearch.profile f (A k) u) t = inner ℝ (g y) u := by
    simpa [y] using
      (HasGradientVectorAt.deriv_lineSearchObjective_apply
        (f := f) (x := A k) (d := u) (t := t) hGradAt :
        deriv (LineSearch.profile f (A k) u) t = inner ℝ (g y) u)
  have hdiff_inner :
      inner ℝ (g y - g (A k)) u ≤ (ε * Real.sin μ) / 2 := by
    have hnorm_bound :
        inner ℝ (g y - g (A k)) u ≤ ‖g y - g (A k)‖ * ‖u‖ :=
      real_inner_le_norm _ _
    rw [hu_norm, mul_one] at hnorm_bound
    exact le_trans hnorm_bound h_grad_close
  have hsum :
      inner ℝ (g y) u =
        inner ℝ (g y - g (A k)) u + inner ℝ (g (A k)) u := by
    rw [inner_sub_left]
    ring
  -- Split the current slope into the base-point slope plus the gradient-difference error.
  rw [hderiv, hsum]
  linarith

/-- Helper for Chapter02 Theorem 2.5.4: on every already-good normalized ray prefix, the scalar
ray derivative norm is controlled by the base gradient norm plus the uniform gradient modulus. -/
lemma rayObjectiveDerivNormBoundOnGoodPrefix
    (A : InexactLineSearchMethod f g)
    (μ αbar ε β : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hβ_le : β ≤ αbar)
    (hprefix :
      ∀ s ∈ Set.Icc (0 : ℝ) β,
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Icc (0 : ℝ) β,
      ‖deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t‖ ≤
        ‖g (A k)‖ + (ε * Real.sin μ) / 2 := by
  intro t ht
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let y : E := A k + t • u
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hdk_ne : A.d k ≠ 0 := by
    intro hdk
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hdk] using hdesc
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hdk_ne))]
    field_simp [norm_ne_zero_iff.mpr hdk_ne]
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hy : y ∈ initialSublevelSet f A.x0 := by
    simpa [y, u] using hprefix t ht
  have hdist_le : dist (A k) y ≤ αbar := by
    calc
      dist (A k) y = ‖t • u‖ := by
        simp [y, dist_eq_norm, sub_eq_add_neg, u, add_comm]
      _ = |t| * ‖u‖ := norm_smul t u
      _ = t := by
        rw [hu_norm, abs_of_nonneg ht.1]
        simp
      _ ≤ β := ht.2
      _ ≤ αbar := hβ_le
  have hGradAt : HasGradientVectorAt f (g y) y := h_hasGradient y hy
  have hderiv :
      deriv (LineSearch.profile f (A k) u) t = inner ℝ (g y) u := by
    simpa [y] using
      (HasGradientVectorAt.deriv_lineSearchObjective_apply
        (f := f) (x := A k) (d := u) (t := t) hGradAt :
        deriv (LineSearch.profile f (A k) u) t = inner ℝ (g y) u)
  have hGradClose :
      ‖g y - g (A k)‖ ≤ (ε * Real.sin μ) / 2 :=
    hαbar_spec hy (hmem k) (by simpa [y, dist_comm] using hdist_le)
  -- Split the current gradient into the base-point value plus a controlled perturbation.
  calc
    ‖deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t‖
        = ‖inner ℝ (g y) u‖ := by simpa [u] using congrArg norm hderiv
    _ ≤ ‖g y‖ * ‖u‖ := norm_inner_le_norm _ _
    _ = ‖g y‖ := by rw [hu_norm, mul_one]
    _ = ‖(g y - g (A k)) + g (A k)‖ := by
      congr 1
      abel_nf
    _ ≤ ‖g y - g (A k)‖ + ‖g (A k)‖ := norm_add_le _ _
    _ ≤ ‖g (A k)‖ + (ε * Real.sin μ) / 2 := by
      linarith

/-- Helper for Chapter02 Theorem 2.5.4: the explicit sequence approaching the `sSup` boundary
from the left has a convergent objective profile whose limit still lies below the initial
objective value. -/
lemma rayObjectiveLeftLimitOfCsSupGoodPrefix
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    {τ : ℝ}
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ αbar)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∃ ℓ ≤ f A.x0, Tendsto
      (fun n : ℕ ↦ f (A k + (τ - (τ / 2) * ((n + 1 : ℝ)⁻¹)) • ((‖A.d k‖)⁻¹ • A.d k)))
      atTop (nhds ℓ) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let ray : ℝ → E := fun s ↦ A k + s • u
  let φ : ℝ → ℝ := fun s ↦ f (A k + s • u)
  let seq : ℕ → ℝ := fun n ↦ τ - (τ / 2) * ((n + 1 : ℝ)⁻¹)
  let C : ℝ := ‖g (A k)‖ + (ε * Real.sin μ) / 2
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hαbar_nonneg : 0 ≤ αbar := by
    linarith
  have hhalf_nonneg : 0 ≤ (ε * Real.sin μ) / 2 := by
    have hzero := hαbar_spec (hmem k) (hmem k) (by simpa using hαbar_nonneg)
    simpa using hzero
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    linarith [norm_nonneg (g (A k)), hhalf_nonneg]
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) τ := by
    intro n
    have hden_ge : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hdiv_le_one : ((n + 1 : ℝ)⁻¹) ≤ 1 := by
      exact inv_le_one_of_one_le₀ hden_ge
    constructor
    · -- The sampled times stay above `τ / 2`.
      dsimp [seq]
      nlinarith
    · -- They approach `τ` strictly from the left.
      dsimp [seq]
      have hterm_nonneg : 0 ≤ (τ / 2) * ((n + 1 : ℝ)⁻¹) := by positivity
      exact sub_le_self _ hterm_nonneg
  have hseq_lt : ∀ n : ℕ, seq n < τ := by
    intro n
    have hterm_pos : 0 < (τ / 2) * ((n + 1 : ℝ)⁻¹) := by positivity
    dsimp [seq]
    linarith
  have hseq_mono : Monotone seq := by
    intro n m hnm
    have hinv :
        ((m + 1 : ℝ)⁻¹) ≤ ((n + 1 : ℝ)⁻¹) := by
      have hnm' : (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hnm
      simpa [one_div] using one_div_le_one_div_of_le (by positivity) hnm'
    dsimp [seq]
    nlinarith [hinv, hτ_pos]
  have hseq_tendsto : Tendsto seq atTop (nhds τ) := by
    have hInv_shift :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (nhds 0))
    have hterm_tendsto :
        Tendsto (fun n : ℕ ↦ (τ / 2) * ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hInv_shift)
    -- The explicit left-approach sequence converges to the candidate endpoint time `τ`.
    dsimp [seq]
    simpa using tendsto_const_nhds.sub hterm_tendsto
  have hpair :
      ∀ n m : ℕ, n ≤ m →
        dist (φ (seq n)) (φ (seq m)) ≤ C * dist (seq n) τ := by
    intro n m hnm
    let β : ℝ := seq m
    have hβ_mem : β ∈ Set.Icc (0 : ℝ) τ := hseq_mem m
    have hβ_lt : β < τ := hseq_lt m
    have hprefixβ :
        ∀ s ∈ Set.Icc (0 : ℝ) β, ray s ∈ initialSublevelSet f A.x0 := by
      intro s hs
      exact hleft s ⟨hs.1, le_trans hs.2 hβ_mem.2⟩ (lt_of_le_of_lt hs.2 hβ_lt)
    have hφ_diff :
        ∀ s ∈ Set.Icc (0 : ℝ) β, DifferentiableAt ℝ φ s := by
      intro s hs
      have hGradAt : HasGradientVectorAt f (g (ray s)) (ray s) :=
        h_hasGradient (ray s) (hprefixβ s hs)
      have hRayDiff : DifferentiableAt ℝ (fun t : ℝ ↦ A k + t • u) s := by
        exact (((hasDerivAt_id' s).smul_const u).const_add (A k)).differentiableAt
      -- Every point of the chosen left prefix is differentiable along the scalar ray.
      change DifferentiableAt ℝ (LineSearch.profile f (A k) u) s
      have hfdiff : DifferentiableAt ℝ f (ray s) := hGradAt.hasFDerivAt.differentiableAt
      exact hfdiff.comp s hRayDiff
    have hderiv_bound :
        ∀ s ∈ Set.Icc (0 : ℝ) β, ‖deriv φ s‖ ≤ C := by
      intro s hs
      change ‖deriv (LineSearch.profile f (A k) u) s‖ ≤ C
      have hbound :=
        rayObjectiveDerivNormBoundOnGoodPrefix
          A μ αbar ε β hε hRule h_hasGradient hgrad_ne hαbar_spec
          (le_trans hβ_mem.2 hτ_le)
          (by simpa [ray, u] using hprefixβ)
          s hs
      simpa [C, u] using hbound
    have hdist_image :
        dist (φ (seq n)) (φ (seq m)) ≤ C * dist (seq n) (seq m) := by
      have hn_mem : seq n ∈ Set.Icc (0 : ℝ) β := by
        exact ⟨(hseq_mem n).1, by simpa [β] using hseq_mono hnm⟩
      have hm_mem : seq m ∈ Set.Icc (0 : ℝ) β := by
        exact ⟨hβ_mem.1, le_rfl⟩
      -- The derivative-norm bound turns the scalar prefix into a Lipschitz interval.
      simpa [Real.dist_eq, abs_sub_comm, dist_comm, φ] using
        norm_image_sub_le_of_norm_deriv_le
          hφ_diff hderiv_bound (convex_Icc _ _)
          hn_mem hm_mem
    have hdist_seq :
        dist (seq n) (seq m) ≤ dist (seq n) τ := by
      have hnm' : seq n ≤ seq m := hseq_mono hnm
      have hnτ : seq n ≤ τ := (hseq_mem n).2
      rw [Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hnm'),
        abs_of_nonpos (sub_nonpos.mpr hnτ)]
      linarith
    exact le_trans hdist_image (mul_le_mul_of_nonneg_left hdist_seq hC_nonneg)
  have hCtendsto :
      Tendsto (fun n : ℕ ↦ C * dist (seq n) τ) atTop (nhds 0) := by
    have hdist_tendsto : Tendsto (fun n : ℕ ↦ dist (seq n) τ) atTop (nhds 0) := by
      have hconstτ : Tendsto (fun _ : ℕ ↦ τ) atTop (nhds τ) := tendsto_const_nhds
      have hsub : Tendsto (fun n : ℕ ↦ seq n - τ) atTop (nhds 0) := by
        simpa using hseq_tendsto.sub hconstτ
      simpa [Real.dist_eq] using hsub.norm
    simpa [C] using tendsto_const_nhds.mul hdist_tendsto
  have himage_cauchy : CauchySeq (fun n : ℕ ↦ φ (seq n)) :=
    cauchySeq_of_le_tendsto_0' (fun n : ℕ ↦ C * dist (seq n) τ) hpair hCtendsto
  obtain ⟨ℓ, hℓ_tendsto⟩ := cauchySeq_tendsto_of_complete himage_cauchy
  have himage_mem :
      ∀ n : ℕ, φ (seq n) ∈ Set.Iic (f A.x0) := by
    intro n
    exact mem_initialSublevelSet.mp (hleft (seq n) (hseq_mem n) (hseq_lt n))
  have hℓ_mem : ℓ ∈ Set.Iic (f A.x0) :=
    isClosed_Iic.mem_of_tendsto hℓ_tendsto (Filter.Eventually.of_forall himage_mem)
  refine ⟨ℓ, hℓ_mem, ?_⟩
  -- The sampled objective sequence is exactly the normalized ray profile evaluated along `seq`.
  simpa [φ, u, seq] using hℓ_tendsto

/-- Helper for Chapter02 Theorem 2.5.4: once a scalar ray profile is continuous from the left at
the candidate first-exit time, the endpoint itself still lies in the initial sublevel set. -/
lemma rayEndpointMemOfLeftContinuousPrefix
    {x0 : E}
    (ray : ℝ → E)
    {τ : ℝ}
    (hτ_pos : 0 < τ)
    (hcont : ContinuousWithinAt (fun s : ℝ ↦ f (ray s)) (Set.Iic τ) τ)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ → ray s ∈ initialSublevelSet f x0) :
    ray τ ∈ initialSublevelSet f x0 := by
  let seq : ℕ → ℝ := fun n ↦ τ - (τ / 2) * ((n + 1 : ℝ)⁻¹)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) τ := by
    intro n
    have hden_ge : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hdiv_le_one : ((n + 1 : ℝ)⁻¹) ≤ 1 := by
      exact inv_le_one_of_one_le₀ hden_ge
    constructor
    · -- The sampled times stay nonnegative because they remain above `τ / 2`.
      dsimp [seq]
      nlinarith
    · -- They stay below `τ`, so the sequence approaches `τ` from the left.
      dsimp [seq]
      have hterm_nonneg : 0 ≤ (τ / 2) * ((n + 1 : ℝ)⁻¹) := by positivity
      exact sub_le_self _ hterm_nonneg
  have hseq_lt : ∀ n : ℕ, seq n < τ := by
    intro n
    have hterm_pos : 0 < (τ / 2) * ((n + 1 : ℝ)⁻¹) := by positivity
    dsimp [seq]
    linarith
  have hseq_tendsto : Tendsto seq atTop (nhds τ) := by
    have hInv_shift :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (nhds 0))
    have hterm_tendsto :
        Tendsto (fun n : ℕ ↦ (τ / 2) * ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hInv_shift)
    -- The left-approximating scalar sequence converges to the endpoint `τ`.
    dsimp [seq]
    simpa using tendsto_const_nhds.sub hterm_tendsto
  have hseq_tendstoWithin : Tendsto seq atTop (nhdsWithin τ (Set.Iic τ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, ?_⟩
    exact Filter.Eventually.of_forall fun n ↦ (hseq_mem n).2
  have himage_tendsto :
      Tendsto (fun n : ℕ ↦ f (ray (seq n))) atTop (nhds (f (ray τ))) :=
    hcont.tendsto.comp hseq_tendstoWithin
  have himage_mem :
      ∀ n : ℕ, f (ray (seq n)) ∈ Set.Iic (f x0) := by
    intro n
    exact mem_initialSublevelSet.mp (hleft (seq n) (hseq_mem n) (hseq_lt n))
  -- Closedness of `Set.Iic (f x0)` passes the left-limit inequality to the endpoint value.
  exact isClosed_Iic.mem_of_tendsto himage_tendsto (Filter.Eventually.of_forall himage_mem)






/-- Helper for Chapter02 Theorem 2.5.4: a gradient-vector witness at the ray point `x + t • d`
differentiate the scalar line-search objective without introducing the heavier `deriv` transport
layer. -/
theorem HasGradientVectorAt.hasDerivAt_lineSearchObjective
    {x d g0 : E} {t : ℝ}
    (hGrad : HasGradientVectorAt f g0 (x + t • d)) :
    HasDerivAt (LineSearch.profile f x d) (inner ℝ g0 d) t := by
  -- Differentiate the affine search ray and compose it with the recorded Fréchet derivative.
  change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • d) (inner ℝ g0 d) t
  have hRay : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  simpa [InnerProductSpace.toDualMap_apply_apply] using
    hGrad.hasFDerivAt.comp_hasDerivAt t hRay






/-- Helper for Chapter02 Theorem 2.5.4: subtract the base linear term from the scalar search
profile so its derivative records the gradient difference directly. -/
abbrev centeredLineSearchObjective (f : E → ℝ) (x u gx : E) : ℝ → ℝ :=
  fun s ↦ LineSearch.profile f x u s - s * inner ℝ gx u

/-- Helper for Chapter02 Theorem 2.5.4: the centered scalar search profile differentiates to the
gradient-difference pairing at each point of the short ray. -/
lemma centeredLineSearchObjective_hasDerivAt
    (x0 : E)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f x0, HasGradientVectorAt f (g y) y)
    {x u : E}
    {β t : ℝ}
    (hsegment :
      ∀ s ∈ Set.Icc (0 : ℝ) β, x + s • u ∈ initialSublevelSet f x0)
    (ht : t ∈ Set.Icc (0 : ℝ) β) :
    HasDerivAt (centeredLineSearchObjective f x u (g x))
      (inner ℝ (g (x + t • u) - g x) u) t := by
  have hGradAt : HasGradientVectorAt f (g (x + t • u)) (x + t • u) :=
    h_hasGradient (x + t • u) (hsegment t ht)
  have hLine :
      HasDerivAt (LineSearch.profile f x u) (inner ℝ (g (x + t • u)) u) t :=
    HasGradientVectorAt.hasDerivAt_lineSearchObjective
      (f := f) (x := x) (d := u) (t := t) hGradAt
  have hLinear :
      HasDerivAt (fun s : ℝ ↦ s * inner ℝ (g x) u) (inner ℝ (g x) u) t := by
    simpa [one_mul] using (hasDerivAt_id' t).mul_const (inner ℝ (g x) u)
  -- Subtract the base linear term so the derivative already has the target normal form.
  have hCenteredRaw :
      HasDerivAt
        (LineSearch.profile f x u - fun s : ℝ ↦ s * inner ℝ (g x) u)
        (inner ℝ (g (x + t • u)) u - inner ℝ (g x) u) t :=
    hLine.sub hLinear
  have hCentered :
      HasDerivAt
        (fun s : ℝ ↦ LineSearch.profile f x u s - s * inner ℝ (g x) u)
        (inner ℝ (g (x + t • u)) u - inner ℝ (g x) u) t := by
    convert hCenteredRaw using 1
    funext s
    rfl
  simpa [centeredLineSearchObjective, inner_sub_left] using hCentered

/-- Helper for Chapter02 Theorem 2.5.4: pointwise differentiability of the centered profile gives
the continuity hypothesis needed by the mean value theorem on the closed short ray. -/
lemma centeredLineSearchObjective_continuousOn
    (x0 : E)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f x0, HasGradientVectorAt f (g y) y)
    {x u : E}
    {β : ℝ}
    (hsegment :
      ∀ s ∈ Set.Icc (0 : ℝ) β, x + s • u ∈ initialSublevelSet f x0) :
    ContinuousOn (centeredLineSearchObjective f x u (g x)) (Set.Icc (0 : ℝ) β) := by
  intro t ht
  -- Reuse the derivative lemma instead of reopening the transport argument here.
  exact
    (centeredLineSearchObjective_hasDerivAt
      (f := f) (g := g) x0 h_hasGradient hsegment ht).continuousAt.continuousWithinAt

/-- Helper for Chapter02 Theorem 2.5.4: on the open short ray, the centered profile is
differentiable because the pointwise derivative formula is already available. -/
lemma centeredLineSearchObjective_differentiableOn
    (x0 : E)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f x0, HasGradientVectorAt f (g y) y)
    {x u : E}
    {β : ℝ}
    (hsegment :
      ∀ s ∈ Set.Icc (0 : ℝ) β, x + s • u ∈ initialSublevelSet f x0) :
    DifferentiableOn ℝ (centeredLineSearchObjective f x u (g x)) (Set.Ioo (0 : ℝ) β) := by
  intro t ht
  have hDiffAt :
      DifferentiableAt ℝ (centeredLineSearchObjective f x u (g x)) t :=
    (centeredLineSearchObjective_hasDerivAt
      (f := f) (g := g) x0 h_hasGradient hsegment ⟨ht.1.le, ht.2.le⟩).differentiableAt
  exact hDiffAt.differentiableWithinAt

/-- Helper for Chapter02 Theorem 2.5.4: the endpoint secant of the centered profile is exactly
the normalized function-value drop minus the base directional derivative. -/
lemma centeredLineSearchObjective_secant_eq
    {x u : E}
    {β : ℝ}
    (hβ : 0 < β) :
    ((f (x + β • u) - f x) / β) - inner ℝ (g x) u =
      ((centeredLineSearchObjective f x u (g x)) β -
        (centeredLineSearchObjective f x u (g x)) 0) / β := by
  have hβne : β ≠ 0 := hβ.ne'
  -- Normalize the centered-profile endpoint slope to the chapter's secant expression.
  dsimp [centeredLineSearchObjective]
  rw [LineSearch.profile_apply, LineSearch.profile_zero]
  field_simp [hβne]
  ring

/-- Helper for Chapter02 Theorem 2.5.4: the centered scalar search profile has an interior
mean-value point whose slope already equals the desired gradient-difference pairing. -/
lemma shortRayCenteredSecant_eq_innerAtInterior
    (x0 : E)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f x0, HasGradientVectorAt f (g y) y)
    {x u : E}
    {β : ℝ}
    (hβ : 0 < β)
    (hsegment :
      ∀ s ∈ Set.Icc (0 : ℝ) β, x + s • u ∈ initialSublevelSet f x0) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) β,
      ((f (x + β • u) - f x) / β) - inner ℝ (g x) u =
        inner ℝ (g (x + ξ • u) - g x) u := by
  obtain ⟨ξ, hξ, hξeq⟩ :=
    exists_deriv_eq_slope (centeredLineSearchObjective f x u (g x))
      hβ
      (centeredLineSearchObjective_continuousOn
        (f := f) (g := g) x0 h_hasGradient hsegment)
      (centeredLineSearchObjective_differentiableOn
        (f := f) (g := g) x0 h_hasGradient hsegment)
  refine ⟨ξ, hξ, ?_⟩
  have hξderiv :
      deriv (centeredLineSearchObjective f x u (g x)) ξ =
        inner ℝ (g (x + ξ • u) - g x) u := by
    exact
      (centeredLineSearchObjective_hasDerivAt
        (f := f) (g := g) x0 h_hasGradient hsegment ⟨hξ.1.le, hξ.2.le⟩).deriv
  exact
    (centeredLineSearchObjective_secant_eq (f := f) (g := g) (x := x) (u := u) hβ).trans <| by
      rw [← hξderiv]
      simpa using hξeq.symm






/-- Helper for Chapter02 Theorem 2.5.4: once the mean-value point is known, the raywise gradient
bound turns its inner-product remainder into the final secant error estimate. -/
lemma shortRayInnerPairingAbs_le_gradDiffNorm
    {x u : E}
    {β C ξ : ℝ}
    (hgrad_bound :
      ∀ s ∈ Set.Icc (0 : ℝ) β, ‖g (x + s • u) - g x‖ ≤ C)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) β) :
    |inner ℝ (g (x + ξ • u) - g x) u| ≤ C * ‖u‖ := by
  -- Bound the inner product by the product of norms, then plug in the short-ray hypothesis.
  exact
    le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (hgrad_bound ξ hξ) (norm_nonneg u))

/-- Helper for Chapter02 Theorem 2.5.4: if the gradient variation along a short ray is bounded
by `C`, then the normalized secant slope differs from the base directional derivative by at most
`C * ‖u‖`. -/
lemma shortRaySecantSlopeError_le_gradDiffNorm
    (x0 : E)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f x0, HasGradientVectorAt f (g y) y)
    {x u : E}
    {β C : ℝ}
    (hβ : 0 < β)
    (hsegment :
      ∀ s ∈ Set.Icc (0 : ℝ) β, x + s • u ∈ initialSublevelSet f x0)
    (hgrad_bound :
      ∀ s ∈ Set.Icc (0 : ℝ) β, ‖g (x + s • u) - g x‖ ≤ C) :
    |((f (x + β • u) - f x) / β) - inner ℝ (g x) u| ≤ C * ‖u‖ := by
  -- Route correction: reuse the canonical interior witness from `SecantSlopeMeanValueCore`
  -- instead of rebuilding the centered-profile derivative ladder in this file.
  obtain ⟨ξ, hξ, hsec⟩ :=
    shortRayCenteredSecant_eq_innerAtInterior
      (f := f) (g := g) x0 h_hasGradient hβ hsegment
  have hξIcc : ξ ∈ Set.Icc (0 : ℝ) β := ⟨hξ.1.le, hξ.2.le⟩
  -- Rewrite the secant error at the mean-value point and apply the pointwise gradient bound there.
  calc
    |((f (x + β • u) - f x) / β) - inner ℝ (g x) u| =
        |inner ℝ (g (x + ξ • u) - g x) u| := by
          rw [hsec]
    _ ≤ C * ‖u‖ :=
      shortRayInnerPairingAbs_le_gradDiffNorm
        (g := g) hgrad_bound hξIcc






/-- Helper for Chapter02 Theorem 2.5.4: every scalar time strictly below the supremum of a
downward-closed good-prefix family already belongs to one previously verified prefix. -/
lemma goodPrefixMemOfLtCsSup
    (x0 : E)
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    (hGood_nonempty : ∃ β : ℝ, Good β)
    (hGood_prefix :
      ∀ ⦃β s : ℝ⦄, Good β → s ∈ Set.Icc (0 : ℝ) β → ray s ∈ initialSublevelSet f x0)
    {s : ℝ}
    (hs_nonneg : 0 ≤ s)
    (hs_lt : s < sSup {β : ℝ | Good β}) :
    ray s ∈ initialSublevelSet f x0 := by
  let S : Set ℝ := {β : ℝ | Good β}
  have hS_nonempty : S.Nonempty := by
    rcases hGood_nonempty with ⟨β, hβ⟩
    exact ⟨β, by simpa [S] using hβ⟩
  rcases exists_lt_of_lt_csSup hS_nonempty (by simpa [S] using hs_lt) with ⟨β, hβS, hsβ⟩
  -- Pick a previously verified good prefix extending past `s` and read off membership there.
  exact hGood_prefix (by simpa [S] using hβS) ⟨hs_nonneg, hsβ.le⟩

/-- Helper for Chapter02 Theorem 2.5.4: once a good-prefix family admits a bridge radius wide
enough to cross the remaining scalar gap to `a`, the `sSup` barrier is impossible. -/
lemma goodPrefixSup_contradictsBridgeRadius
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {β τ a δbridge : ℝ}
    (hS_nonempty : ({γ : ℝ | Good γ} : Set ℝ).Nonempty)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hGood_bounds : ∀ ⦃γ : ℝ⦄, Good γ → γ ∈ Set.Icc (0 : ℝ) β)
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ → s ∈ Set.Icc (0 : ℝ) γ → ray s ∈ initialSublevelSet f x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ, ray s ∈ initialSublevelSet f x0) →
        Good γ)
    (hbridge :
      ∀ ⦃γ s : ℝ⦄, Good γ →
        s ∈ Set.Ioc γ (min β (γ + δbridge)) →
        ray s ∈ initialSublevelSet f x0)
    (ha : a ∈ Set.Icc (0 : ℝ) β)
    (hgap : τ < a)
    (hgap_bridge : a - δbridge / 2 < τ) :
    False := by
  let S : Set ℝ := {γ : ℝ | Good γ}
  have hδbridge_pos : 0 < δbridge := by
    linarith
  obtain ⟨γ, hγS, hclose⟩ :=
    exists_lt_of_lt_csSup hS_nonempty (by simpa [S, hτ_eq] using hgap_bridge)
  have hγ : Good γ := by
    simpa [S] using hγS
  have hγ_leτ : γ ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa [S] using hγ)
  have ha_lt_bridge : a < γ + δbridge := by
    linarith
  have ha_good : Good a := by
    refine hmkGood ha ?_
    intro s hs
    by_cases hs_le_γ : s ≤ γ
    · -- The old good prefix already covers the left part up to `γ`.
      exact hGood_prefix hγ ⟨hs.1, hs_le_γ⟩
    · -- The prescribed bridge radius covers the remaining interval from `γ` up to `a`.
      have hs_gt_γ : γ < s := lt_of_not_ge hs_le_γ
      have hs_bridge : s ∈ Set.Ioc γ (min β (γ + δbridge)) := by
        refine ⟨hs_gt_γ, ?_⟩
        exact le_min (le_trans hs.2 ha.2) (le_of_lt (lt_of_le_of_lt hs.2 ha_lt_bridge))
      exact hbridge hγ hs_bridge
  have ha_leτ : a ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa [S] using ha_good)
  exact (not_lt_of_ge ha_leτ hgap).elim

/-- Helper for Chapter02 Theorem 2.5.4: once a verified prefix and a verified bridge interval
reach a capped endpoint, that endpoint becomes a new good prefix. -/
lemma goodPrefixExtendToCap
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {β γ b : ℝ}
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ → s ∈ Set.Icc (0 : ℝ) γ → ray s ∈ initialSublevelSet f x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ, ray s ∈ initialSublevelSet f x0) →
        Good γ)
    (hγ : Good γ)
    (hb : b ∈ Set.Icc (0 : ℝ) β)
    (hγ_le_b : γ ≤ b)
    (hbridge :
      ∀ s ∈ Set.Ioc γ b, ray s ∈ initialSublevelSet f x0) :
    Good b := by
  -- Assemble the old prefix on `[0, γ]` with the new bridge interval `(γ, b]`.
  refine hmkGood hb ?_
  intro s hs
  by_cases hs_le_γ : s ≤ γ
  · exact hGood_prefix hγ ⟨hs.1, hs_le_γ⟩
  · have hs_gt_γ : γ < s := lt_of_not_ge hs_le_γ
    exact hbridge s ⟨hs_gt_γ, hs.2⟩

/-- Helper for Chapter02 Theorem 2.5.4: a fixed local bridge radius below the strict suffix
start contradicts maximality of the good-prefix `sSup`. -/
lemma goodPrefixSup_contradictsLocalBridge
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {β τ a δloc : ℝ}
    (hS_nonempty : ({γ : ℝ | Good γ} : Set ℝ).Nonempty)
    (hS_bdd : BddAbove {γ : ℝ | Good γ})
    (hτ_eq : τ = sSup {γ : ℝ | Good γ})
    (hGood_bounds : ∀ ⦃γ : ℝ⦄, Good γ → γ ∈ Set.Icc (0 : ℝ) β)
    (hGood_prefix :
      ∀ ⦃γ s : ℝ⦄, Good γ → s ∈ Set.Icc (0 : ℝ) γ → ray s ∈ initialSublevelSet f x0)
    (hmkGood :
      ∀ {γ : ℝ},
        γ ∈ Set.Icc (0 : ℝ) β →
        (∀ s ∈ Set.Icc (0 : ℝ) γ, ray s ∈ initialSublevelSet f x0) →
        Good γ)
    (hbridge :
      ∀ ⦃γ s : ℝ⦄, Good γ → γ < a →
        s ∈ Set.Ioc γ (min a (γ + δloc)) →
        ray s ∈ initialSublevelSet f x0)
    (hδloc_pos : 0 < δloc)
    (ha : a ∈ Set.Icc (0 : ℝ) β)
    (hgap : τ < a) :
    False := by
  let S : Set ℝ := {γ : ℝ | Good γ}
  have hhalf_pos : 0 < δloc / 2 := by positivity
  have hbelow_sup : τ - δloc / 2 < sSup S := by
    rw [← hτ_eq]
    exact sub_lt_self τ hhalf_pos
  obtain ⟨γ, hγS, _hγ_close⟩ :=
    exists_lt_of_lt_csSup hS_nonempty (by simpa [S] using hbelow_sup)
  have hγ : Good γ := by
    simpa [S] using hγS
  have hγ_leτ : γ ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa [S] using hγ)
  have hγ_lt_a : γ < a := lt_of_le_of_lt hγ_leτ hgap
  let b : ℝ := min a (γ + δloc / 2)
  have hb : b ∈ Set.Icc (0 : ℝ) β := by
    refine ⟨?_, ?_⟩
    · have hγ_nonneg : 0 ≤ γ := (hGood_bounds hγ).1
      have hγ_half_nonneg : 0 ≤ γ + δloc / 2 := by linarith
      dsimp [b]
      exact le_min ha.1 hγ_half_nonneg
    · exact le_trans (min_le_left _ _) ha.2
  have hγ_le_b : γ ≤ b := by
    -- The chosen cap stays strictly to the right of `γ`.
    dsimp [b]
    refine le_min ?_ ?_
    · exact le_trans hγ_leτ hgap.le
    · linarith
  have hτ_lt_b : τ < b := by
    -- Choosing `γ` within `δloc / 2` of `τ` lets the local bridge step past `τ`.
    dsimp [b]
    refine lt_min hgap ?_
    linarith
  have hb_le_bridge :
      b ≤ min a (γ + δloc) := by
    dsimp [b]
    apply min_le_min
    · rfl
    · linarith
  have hb_good : Good b := by
    -- Extend the old prefix at `γ` across the local bridge interval up to `b`.
    refine goodPrefixExtendToCap ray Good hGood_prefix hmkGood hγ hb hγ_le_b ?_
    intro s hs
    have hs_bridge : s ∈ Set.Ioc γ (min a (γ + δloc)) := by
      exact ⟨hs.1, le_trans hs.2 hb_le_bridge⟩
    exact hbridge hγ hγ_lt_a hs_bridge
  have hb_leτ : b ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa [S] using hb_good)
  exact (not_lt_of_ge hb_leτ hτ_lt_b).elim

/-- Helper for Chapter02 Theorem 2.5.4: once the shifted good-prefix family reaches a strict-left
seed `β`, a fixed bridge on `(β, min c (β + δloc / 2)]` contradicts maximality of the shifted
`sSup`. -/
lemma shiftedGoodPrefixExtendPastSup
    {x0 : E}
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    {c τ β δloc : ℝ}
    (hS_bdd : BddAbove {ρ : ℝ | Good ρ})
    (hτ_eq : τ = sSup {ρ : ℝ | Good ρ})
    (hGood_prefix :
      ∀ ⦃ρ s : ℝ⦄, Good ρ → s ∈ Set.Icc (0 : ℝ) ρ → ray s ∈ initialSublevelSet f x0)
    (hmkGood :
      ∀ {ρ : ℝ},
        ρ ∈ Set.Icc (0 : ℝ) c →
        (∀ s ∈ Set.Icc (0 : ℝ) ρ, ray s ∈ initialSublevelSet f x0) →
        Good ρ)
    (hβ_good : Good β)
    (hb : min c (β + δloc / 2) ∈ Set.Icc (0 : ℝ) c)
    (hβ_le_b : β ≤ min c (β + δloc / 2))
    (hbridge :
      ∀ s ∈ Set.Ioc β (min c (β + δloc / 2)), ray s ∈ initialSublevelSet f x0)
    (hτ_lt_b : τ < min c (β + δloc / 2)) :
    False := by
  have hb_good : Good (min c (β + δloc / 2)) := by
    -- Extend the shifted prefix from `β` across the fixed bridge and turn it into a new good cap.
    exact goodPrefixExtendToCap ray Good hGood_prefix hmkGood hβ_good hb hβ_le_b hbridge
  have hb_le_τ : min c (β + δloc / 2) ≤ τ := by
    rw [hτ_eq]
    exact le_csSup hS_bdd (by simpa using hb_good)
  exact (not_lt_of_ge hb_le_τ hτ_lt_b).elim

/-- Helper for Chapter02 Theorem 2.5.4: once a normalized ray point is already in the initial
sublevel set and the scalar derivative there is negative, the ray stays in that sublevel set on
a short right interval. -/
lemma normalizedRayExtendPastOfEndpointDerivNeg
    {x x0 u : E}
    {τ αbar : ℝ}
    (hτ_lt : τ < αbar)
    (hy : x + τ • u ∈ initialSublevelSet f x0)
    (hderiv : deriv (LineSearch.profile f x u) τ < 0) :
    ∃ η > 0, ∀ s ∈ Set.Ioc τ (min αbar (τ + η)),
      x + s • u ∈ initialSublevelSet f x0 := by
  let φ : ℝ → ℝ := LineSearch.profile f x u
  let h : ℝ → ℝ := fun s ↦ φ s - φ τ
  have hsign := by
    -- Apply the one-dimensional derivative test to the shifted scalar profile.
    have hhderiv : deriv h τ < 0 := by
      simpa [h, φ] using hderiv
    have hhzero : h τ = 0 := by
      simp [h]
    exact eventually_nhdsWithin_sign_eq_of_deriv_neg
      hhderiv
      hhzero
  have hgt_eventually :
      {s : ℝ | s ≤ αbar ∧ h s < 0} ∈ nhdsWithin τ (Set.Ioi τ) := by
    have hsign_gt :
        {s : ℝ | h s < 0} ∈ nhdsWithin τ (Set.Ioi τ) := by
      filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hτs
      have hsign_tau_sub : SignType.sign (τ - s) = -1 := by
        exact sign_eq_neg_one_iff.mpr (sub_neg.mpr (show τ < s from hτs))
      have hsign_h : SignType.sign (h s) = -1 := by
        rw [hsign_tau_sub] at hs
        exact hs
      exact sign_eq_neg_one_iff.mp hsign_h
    have hle_eventually :
        {s : ℝ | s ≤ αbar} ∈ nhdsWithin τ (Set.Ioi τ) := by
      exact mem_of_superset (Ioc_mem_nhdsGT hτ_lt) fun s hs ↦ hs.2
    exact inter_mem hle_eventually hsign_gt
  rcases (mem_nhdsGT_iff_exists_Ioc_subset.mp (by simpa using hgt_eventually)) with
    ⟨u', hu'_gt, hu'_subset⟩
  have hmin_gt : τ < min αbar u' := lt_min hτ_lt hu'_gt
  refine ⟨min αbar u' - τ, sub_pos.mpr hmin_gt, ?_⟩
  intro s hs
  have hs_bound : s ≤ min αbar u' := by
    have hsum : τ + (min αbar u' - τ) = min αbar u' := by ring_nf
    have hendpoint : min αbar (τ + (min αbar u' - τ)) = min αbar u' := by
      rw [hsum, min_eq_right (min_le_left _ _)]
    simpa [hendpoint] using hs.2
  have hs' : s ∈ Set.Ioc τ u' := ⟨hs.1, le_trans hs_bound (min_le_right _ _)⟩
  have hhs : h s < 0 := (hu'_subset hs').2
  have hphi_le : φ s ≤ f x0 := by
    have hphi_tau : φ τ ≤ f x0 := by
      simpa [φ, LineSearch.profile_apply] using mem_initialSublevelSet.mp hy
    have hphi_lt : φ s < φ τ := by
      simpa [h] using hhs
    exact le_trans (le_of_lt hphi_lt) hphi_tau
  -- Convert the negative shifted-value witness back to the ray-point sublevel inequality.
  simpa [φ, LineSearch.profile_apply] using hphi_le

/-- Helper for Chapter02 Theorem 2.5.4: every already-good interior point on a normalized
Goldstein ray extends to a short right interval inside the initial sublevel set. -/
lemma goldsteinGoodPointExtendsRight
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + t • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (ht_lt : t < αbar) :
    ∃ η > 0, ∀ s ∈ Set.Ioc t (min αbar (t + η)),
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hderiv_le :
      deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t ≤
        -((ε * Real.sin μ) / 2) :=
    goldsteinNormalizedRayDerivLeNegHalfGap
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec hkε ht hy
  have hhalf_pos : 0 < (ε * Real.sin μ) / 2 := by
    positivity
  have hderiv_neg :
      deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t < 0 := by
    linarith
  -- The derivative half-gap converts the current good point into a short right extension.
  simpa using
    (normalizedRayExtendPastOfEndpointDerivNeg ht_lt hy hderiv_neg)

/-- Helper for Chapter02 Theorem 2.5.4: shifting the normalized Goldstein ray to a verified
point preserves the same derivative half-gap at the new base point. -/
lemma shiftedNormalizedRayDerivLeNegHalfGap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    deriv
        (LineSearch.profile
          f
          (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))
          ((‖A.d k‖)⁻¹ • A.d k))
        0 ≤
      -((ε * Real.sin μ) / 2) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let y : E := A k + γ • u
  have hGradAt : HasGradientVectorAt f (g y) y := h_hasGradient y hy
  have hshift :
      deriv (LineSearch.profile f y u) 0 = inner ℝ (g y) u := by
    -- Differentiate the shifted ray directly at its new base point.
    simpa [zero_smul] using
      (HasGradientVectorAt.deriv_lineSearchObjective_apply
        (x := y) (d := u) (g0 := g y) (t := 0)
        (by simpa [zero_smul] using hGradAt))
  have horig :
      deriv (LineSearch.profile f (A k) u) γ = inner ℝ (g y) u := by
    -- The original normalized ray has the same tangent vector at the shifted point.
    simpa [y] using
      (HasGradientVectorAt.deriv_lineSearchObjective_apply
        (x := A k) (d := u) (g0 := g y) (t := γ) hGradAt)
  have hbase :
      deriv (LineSearch.profile f (A k) u) γ ≤ -((ε * Real.sin μ) / 2) :=
    goldsteinNormalizedRayDerivLeNegHalfGap
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec hkε hγ hy
  -- Both line-search objectives differentiate to the same gradient pairing at the shifted point.
  calc
    deriv (LineSearch.profile f y u) 0 = inner ℝ (g y) u := hshift
    _ = deriv (LineSearch.profile f (A k) u) γ := horig.symm
    _ ≤ -((ε * Real.sin μ) / 2) := hbase

/-- Helper for Chapter02 Theorem 2.5.4: a verified normalized Goldstein ray point extends to the
right up to any smaller cap before `αbar`. -/
lemma goldsteinGoodPointExtendsRightBeforeCap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ a : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hγ_lt_a : γ < a)
    (ha_le : a ≤ αbar) :
    ∃ η > 0, ∀ s ∈ Set.Ioc γ (min a (γ + η)),
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  obtain ⟨η, hη_pos, hη_extend⟩ :=
    goldsteinGoodPointExtendsRight
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hγ hy (lt_of_lt_of_le hγ_lt_a ha_le)
  refine ⟨η, hη_pos, ?_⟩
  intro s hs
  have hs_le_a : s ≤ a := le_trans hs.2 (min_le_left _ _)
  have hs_le_shift : s ≤ γ + η := le_trans hs.2 (min_le_right _ _)
  have hs_full : s ∈ Set.Ioc γ (min αbar (γ + η)) := by
    refine ⟨hs.1, le_min ?_ hs_le_shift⟩
    exact le_trans hs_le_a ha_le
  -- Restrict the existing right-extension witness from `αbar` down to the requested cap `a`.
  exact hη_extend s hs_full

/-- Helper for Chapter02 Theorem 2.5.4: on any normalized Goldstein ray interval already known
to stay inside the initial sublevel set, the scalar ray profile is strictly decreasing. -/
lemma normalizedRayStrictAntiOnGoodInterval
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ b : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγb : γ < b)
    (hb_le : b ≤ αbar)
    (hgood :
      ∀ s ∈ Set.Icc γ b,
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    StrictAntiOn (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k))) (Set.Icc γ b) := by
  -- Route correction: the remaining closure argument only needs scalar monotonicity on intervals
  -- that are already known good; this avoids asking one local extension witness to span a gap.
  refine strictAntiOn_of_deriv_neg (convex_Icc γ b) ?_ ?_
  · intro t ht
    -- Every point on the verified interval carries the ambient gradient witness, so the scalar
    -- ray profile is continuous there.
    have hGradAt :
        HasGradientVectorAt f (g (A k + t • ((‖A.d k‖)⁻¹ • A.d k)))
          (A k + t • ((‖A.d k‖)⁻¹ • A.d k)) :=
      h_hasGradient _ (hgood t ht)
    have hRayDiff :
        DifferentiableAt ℝ
          (fun s : ℝ ↦ A k + s • ((‖A.d k‖)⁻¹ • A.d k)) t := by
      exact
        (((hasDerivAt_id' t).smul_const ((‖A.d k‖)⁻¹ • A.d k)).const_add (A k)).differentiableAt
    have hCompDiff :
        DifferentiableAt ℝ
          (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k))) t := by
      exact hGradAt.hasFDerivAt.differentiableAt.comp t hRayDiff
    exact hCompDiff.continuousAt.continuousWithinAt
  · intro t ht
    -- Inside the good interval, the derivative half-gap is uniformly negative.
    rw [interior_Icc] at ht
    have htIccγb : t ∈ Set.Icc γ b := ⟨ht.1.le, ht.2.le⟩
    have htIcc0αbar : t ∈ Set.Icc (0 : ℝ) αbar := by
      exact ⟨le_trans hγ_nonneg ht.1.le, le_trans ht.2.le hb_le⟩
    have hderiv_le :
        deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t ≤
          -((ε * Real.sin μ) / 2) :=
      goldsteinNormalizedRayDerivLeNegHalfGap
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec
        hkε htIcc0αbar (hgood t htIccγb)
    have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
      have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
        InnerProductGeometry.angle_nonneg _ _
      have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
        h_angle 0 (hgrad_ne 0)
      linarith
    have hmu_lt_pi : μ < Real.pi := by
      linarith [Real.pi_pos, hmu_le_pi_div_two]
    have hsin_pos : 0 < Real.sin μ :=
      Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
    have hhalf_pos : 0 < (ε * Real.sin μ) / 2 := by
      positivity
    have hderiv_neg :
        deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t < 0 := by
      linarith
    change deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t < 0
    exact hderiv_neg

/-- Helper for Chapter02 Theorem 2.5.4: once a good interval starts at a point of the normalized
Goldstein ray, every strictly later point on that interval has objective value below the initial
objective level. -/
lemma normalizedRayValue_lt_initial_on_Ioc_goodInterval
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ b : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγb : γ < b)
    (hb_le : b ≤ αbar)
    (hgood :
      ∀ s ∈ Set.Icc γ b,
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ s ∈ Set.Ioc γ b,
      f (A k + s • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  let φ : ℝ → ℝ := fun s ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k))
  have hanti :
      StrictAntiOn φ (Set.Icc γ b) :=
    normalizedRayStrictAntiOnGoodInterval
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hγ_nonneg hγb hb_le hgood
  have hγ_mem :
      A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 :=
    hgood γ ⟨le_rfl, hγb.le⟩
  intro s hs
  -- The monotone ray profile turns the left endpoint sublevel inequality into strict slack at
  -- every strictly later scalar time.
  have hsIcc : s ∈ Set.Icc γ b := ⟨hs.1.le, hs.2⟩
  have hs_lt :
      φ s < φ γ :=
    hanti ⟨le_rfl, hγb.le⟩ hsIcc hs.1
  exact lt_of_lt_of_le hs_lt (mem_initialSublevelSet.mp hγ_mem)

/-- Helper for Chapter02 Theorem 2.5.4: once the whole normalized short ray is known to stay in
the initial sublevel set, any shorter accepted segment inherits the same membership. -/
lemma goldsteinAcceptedStepSegment_memInitialSublevelSet
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar : ℝ}
    (hshort :
      ∀ t ∈ Set.Icc (0 : ℝ) αbar,
        A k + t • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    {β : ℝ}
    (hβ_le : β ≤ αbar) :
    ∀ s ∈ Set.Icc (0 : ℝ) β,
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro s hs
  -- Restrict the verified short ray from `[0, αbar]` to the accepted segment `[0, β]`.
  exact hshort s ⟨hs.1, le_trans hs.2 hβ_le⟩

/-- Helper for Chapter02 Theorem 2.5.4: rewriting the accepted iterate update transfers the
known iterate membership to the concrete accepted endpoint on the normalized search ray. -/
lemma goldsteinAcceptedEndpoint_memInitialSublevelSet
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {β : ℝ}
    (hmem : A (k + 1) ∈ initialSublevelSet f A.x0)
    (hstep_segment :
      A (k + 1) = A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :
    A k + β • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- The accepted endpoint is exactly the next iterate after rewriting the step update.
  simpa [hstep_segment] using hmem

/-- Helper for Chapter02 Theorem 2.5.4: once the accepted endpoint lies in
`initialSublevelSet f A.x0`, the scalar ray profile is continuous there. -/
lemma goldsteinAcceptedEndpointContinuousWithinAt
    (A : InexactLineSearchMethod f g)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    {k : ℕ}
    {β : ℝ}
    (hendpoint :
      A k + β • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ContinuousWithinAt
      (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k)))
      (Set.Icc (0 : ℝ) β) β := by
  have hGradAt :
      HasGradientVectorAt f (g (A k + β • ((‖A.d k‖)⁻¹ • A.d k)))
        (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :=
    h_hasGradient _ hendpoint
  have hRayDiff :
      DifferentiableAt ℝ
        (fun s : ℝ ↦ A k + s • ((‖A.d k‖)⁻¹ • A.d k)) β := by
    -- The scalar affine ray is smooth at the accepted endpoint.
    exact
      (((hasDerivAt_id' β).smul_const ((‖A.d k‖)⁻¹ • A.d k)).const_add (A k)).differentiableAt
  have hCompDiff :
      DifferentiableAt ℝ
        (fun s : ℝ ↦ f (A k + s • ((‖A.d k‖)⁻¹ • A.d k))) β := by
    -- Compose the ambient differentiability witness with the scalar search ray.
    have hfdiff :
        DifferentiableAt ℝ f (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :=
      hGradAt.hasFDerivAt.differentiableAt
    exact hfdiff.comp β hRayDiff
  exact hCompDiff.continuousAt.continuousWithinAt

/-- Helper for Chapter02 Theorem 2.5.4: strict endpoint slack on the accepted segment and
continuity at that endpoint produce a left suffix where the scalar ray profile stays strictly
below the initial objective value. -/
lemma goldsteinAcceptedEndpointHasLeftStrictSuffix
    {x0 : E}
    (ray : ℝ → E)
    {β : ℝ}
    (hendpoint_lt : f (ray β) < f x0)
    (hcont : ContinuousWithinAt (fun s : ℝ ↦ f (ray s)) (Set.Icc (0 : ℝ) β) β) :
    ∃ δ > 0, ∀ s ∈ Set.Icc (max 0 (β - δ)) β, f (ray s) < f x0 := by
  let T : Set ℝ := Set.Iio (f x0)
  have hT_mem : T ∈ nhds (f (ray β)) := by
    -- The strict endpoint inequality places the endpoint value in an open scalar neighborhood.
    exact isOpen_Iio.mem_nhds hendpoint_lt
  have hpre :
      (fun s : ℝ ↦ f (ray s)) ⁻¹' T ∈ nhdsWithin β (Set.Icc (0 : ℝ) β) := by
    -- Pull the scalar neighborhood back along the continuous accepted-ray profile.
    exact hcont.preimage_mem_nhdsWithin hT_mem
  rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨ε, hε_pos, hε_subset⟩
  refine ⟨ε / 2, by positivity, ?_⟩
  intro s hs
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) β := by
    exact ⟨le_trans (le_max_left _ _) hs.1, hs.2⟩
  have hs_ball : s ∈ Metric.ball β ε := by
    -- The halved suffix radius stays strictly inside the original metric neighborhood of `β`.
    rw [Metric.mem_ball, Real.dist_eq]
    have hs_nonpos : s - β ≤ 0 := sub_nonpos.mpr hs.2
    rw [abs_of_nonpos hs_nonpos]
    have hs_lower : β - ε / 2 ≤ s := by
      exact le_trans (le_max_right _ _) hs.1
    linarith
  have hs_memT : s ∈ (fun s : ℝ ↦ f (ray s)) ⁻¹' T := hε_subset ⟨hs_ball, hs_Icc⟩
  simpa [T] using hs_memT

/-- Helper for Chapter02 Theorem 2.5.4: the Goldstein upper inequality makes the accepted
endpoint lie strictly below the initial objective level once the current iterate is already in the
initial sublevel set. -/
lemma goldsteinAcceptedEndpoint_lt_initial
    (A : InexactLineSearchMethod f g)
    (ρ : ℝ)
    (hε : A.ε = 0)
    (hρ : GoldsteinParameters ρ)
    {k : ℕ}
    (hk : g (A k) ≠ 0)
    (hk_mem : A k ∈ initialSublevelSet f A.x0)
    (hα_pos : 0 < A.α k)
    (hUpper :
      f (A k + A.α k • A.d k) ≤
        f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k))
    {β : ℝ}
    (hstep_segment :
      A (k + 1) = A k + β • ((‖A.d k‖)⁻¹ • A.d k)) :
    f (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr hk
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  rcases goldsteinParameters_iff.mp hρ with ⟨hρ_pos, _⟩
  have hupdate : A (k + 1) = A k + A.α k • A.d k := by
    simpa [InexactLineSearchMethod.coe_apply] using A.update k hcontinue
  have hUpper_iter :
      f (A (k + 1)) ≤
        f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) := by
    simpa [hupdate] using hUpper
  have hUpper_segment :
      f (A k + β • ((‖A.d k‖)⁻¹ • A.d k)) ≤
        f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) := by
    simpa [hstep_segment] using hUpper_iter
  have hprod_neg :
      ρ * A.α k * inner ℝ (g (A k)) (A.d k) < 0 := by
    exact mul_neg_of_pos_of_neg (mul_pos hρ_pos hα_pos) hdesc
  have hbase_le : f (A k) ≤ f A.x0 := mem_initialSublevelSet.mp hk_mem
  -- The accepted endpoint is strictly lower than the current iterate, hence below `f A.x0`.
  exact lt_of_le_of_lt hUpper_segment <| by
    linarith

/-- Helper for Chapter02 Theorem 2.5.4: a good endpoint together with a short right extension
upgrades the verified normalized-ray prefix to a slightly larger good prefix. -/
lemma goldsteinGoodPrefix_extend
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar τ η : ℝ}
    (hτ_pos : 0 < τ)
    (hτ_lt : τ < αbar)
    (hη_pos : 0 < η)
    (hτ_mem :
      A k + τ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hη_extend :
      ∀ s ∈ Set.Ioc τ (min αbar (τ + η)),
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    min αbar (τ + η / 2) ∈ Set.Icc (0 : ℝ) αbar ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (min αbar (τ + η / 2)),
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hβ_gt : τ < min αbar (τ + η / 2) := by
    -- The midpoint of the extension interval stays strictly to the right of `τ`.
    apply lt_min
    · exact hτ_lt
    · linarith
  have hβ_le : min αbar (τ + η / 2) ≤ αbar := by
    -- The enlarged prefix still respects the ambient short-ray bound.
    exact min_le_left _ _
  have hβ_nonneg : 0 ≤ min αbar (τ + η / 2) := le_of_lt (lt_trans hτ_pos hβ_gt)
  refine ⟨⟨hβ_nonneg, hβ_le⟩, ?_⟩
  intro s hs
  by_cases hs_le_τ : s ≤ τ
  · -- Points that stay to the left of `τ` are handled by the previous prefix plus the endpoint.
    rcases lt_or_eq_of_le hs_le_τ with hs_lt_τ | hs_eq_τ
    · exact hleft s ⟨hs.1, hs_le_τ⟩ hs_lt_τ
    · simpa [hs_eq_τ] using hτ_mem
  · -- Points beyond `τ` lie in the new right-extension interval.
    have hs_gt_τ : τ < s := lt_of_not_ge hs_le_τ
    have hβ_le_extend : min αbar (τ + η / 2) ≤ min αbar (τ + η) := by
      apply min_le_min
      · rfl
      · linarith
    have hs_extend : s ∈ Set.Ioc τ (min αbar (τ + η)) := by
      exact ⟨hs_gt_τ, le_trans hs.2 hβ_le_extend⟩
    exact hη_extend s hs_extend

/-- Helper for Chapter02 Theorem 2.5.4: once a shifted normalized-ray segment of length `b`
stays inside the initial sublevel set and `b` is below the quarter-gap uniform-continuity radius,
the corresponding secant slope is uniformly negative. -/
lemma shiftedNormalizedRaySecantSlope_le_negQuarterGap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε δloc : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ b : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hb_pos : 0 < b)
    (hb_lt : b < δloc)
    (hsegment :
      ∀ t ∈ Set.Icc (0 : ℝ) b,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ((f (A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k)) -
          f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))) / b) ≤
      -((ε * Real.sin μ) / 4) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let y0 : E := A k + γ • u
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hdk_ne : A.d k ≠ 0 := by
    intro hdk
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hdk] using hdesc
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hdk_ne))]
    field_simp [norm_ne_zero_iff.mpr hdk_ne]
  have hshift_deriv :
      deriv (LineSearch.profile f y0 u) 0 ≤ -((ε * Real.sin μ) / 2) := by
    -- Move the derivative half-gap estimate from the original normalized ray to the shifted base
    -- point `y0`.
    simpa [u, y0] using
      shiftedNormalizedRayDerivLeNegHalfGap
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec
        hkε hγ hy
  have hGradAt : HasGradientVectorAt f (g y0) y0 := h_hasGradient y0 hy
  have hshift_inner :
      inner ℝ (g y0) u ≤ -((ε * Real.sin μ) / 2) := by
    have hderiv_eq :
        deriv (LineSearch.profile f y0 u) 0 = inner ℝ (g y0) u := by
      simpa [u, y0, zero_smul] using
        (HasGradientVectorAt.deriv_lineSearchObjective_apply
          (x := y0) (d := u) (g0 := g y0) (t := 0)
          (by simpa [zero_smul] using hGradAt))
    linarith
  have hsegment_shift :
      ∀ t ∈ Set.Icc (0 : ℝ) b, y0 + t • u ∈ initialSublevelSet f A.x0 := by
    intro t ht
    -- Rewrite the shifted segment back to the original normalized ray coordinates.
    simpa [u, y0, add_assoc, add_left_comm, add_comm, add_smul] using hsegment t ht
  have hshift_dist :
      ∀ t ∈ Set.Icc (0 : ℝ) b, dist (y0 + t • u) y0 ≤ δloc := by
    intro t ht
    -- Every point on the shifted short ray remains within the local quarter-gap radius.
    calc
      dist (y0 + t • u) y0 = ‖t • u‖ := by
        rw [dist_eq_norm, add_sub_cancel_left]
      _ = |t| * ‖u‖ := norm_smul t u
      _ = t := by
        rw [hu_norm, abs_of_nonneg ht.1, mul_one]
      _ ≤ b := ht.2
      _ ≤ δloc := hb_lt.le
  have hquarter_gap_grad :
      ∀ t ∈ Set.Icc (0 : ℝ) b, ‖g (y0 + t • u) - g y0‖ ≤ (ε * Real.sin μ) / 4 := by
    intro t ht
    -- The local modulus estimate applies pointwise along the shifted segment `[0, b]`.
    exact hδloc_spec (hsegment_shift t ht) hy (hshift_dist t ht)
  have hsecant_small :
      |((f (y0 + b • u) - f y0) / b) - inner ℝ (g y0) u| ≤
        (ε * Real.sin μ) / 4 := by
    -- Route correction: use the current direct secant-error theorem instead of the old interior
    -- witness API.
    calc
      |((f (y0 + b • u) - f y0) / b) - inner ℝ (g y0) u| ≤
          ((ε * Real.sin μ) / 4) * ‖u‖ := by
            exact
              shortRaySecantSlopeError_le_gradDiffNorm
                (f := f) (g := g) A.x0 h_hasGradient hb_pos hsegment_shift hquarter_gap_grad
      _ = (ε * Real.sin μ) / 4 := by rw [hu_norm, mul_one]
  have hsecant_upper :
      ((f (y0 + b • u) - f y0) / b) ≤
        inner ℝ (g y0) u + (ε * Real.sin μ) / 4 := by
    have hright := (abs_le.mp hsecant_small).2
    linarith
  -- Combine the shifted-base derivative half-gap with the secant-error quarter-gap.
  have hfinal :
      ((f (y0 + b • u) - f y0) / b) ≤ -((ε * Real.sin μ) / 4) := by
    linarith
  simpa [u, y0, add_assoc, add_left_comm, add_comm, add_smul] using hfinal

/-- Helper for Chapter02 Theorem 2.5.4: on every shifted good prefix shorter than the quarter-gap
uniform-continuity radius, the shifted normalized ray stays below the corresponding affine
barrier with slope `(ε * Real.sin μ) / 4`. -/
lemma shiftedNormalizedRayAffineBarrierOnGoodPrefix
    (A : InexactLineSearchMethod f g)
    (μ αbar ε δloc : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ b : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hb_lt : b < δloc)
    (hsegment :
      ∀ t ∈ Set.Icc (0 : ℝ) b,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Icc (0 : ℝ) b,
      f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) ≤
        f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - t * ((ε * Real.sin μ) / 4) := by
  intro t ht
  by_cases ht_zero : t = 0
  · -- The affine barrier is exact at the shifted base point.
    simp [ht_zero]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
    have ht_lt : t < δloc := lt_of_le_of_lt ht.2 hb_lt
    have hprefix :
        ∀ r ∈ Set.Icc (0 : ℝ) t,
          A k + (γ + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      intro r hr
      exact hsegment r ⟨hr.1, le_trans hr.2 ht.2⟩
    have hsecant :
        ((f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) -
              f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))) / t) ≤
          -((ε * Real.sin μ) / 4) := by
      -- Restrict the good shifted prefix from `[0, b]` down to `[0, t]`.
      exact shiftedNormalizedRaySecantSlope_le_negQuarterGap
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec
        hδloc_spec hkε hγ hy ht_pos ht_lt hprefix
    have hscaled :
        f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) -
            f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) ≤
          t * (-((ε * Real.sin μ) / 4)) := by
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hsecant' := hsecant
      field_simp [ht_ne] at hsecant'
      have hmul :
          (4 : ℝ) *
              (f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) -
                f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))) ≤
            (4 : ℝ) * (t * (-((ε * Real.sin μ) / 4))) := by
        calc
          (4 : ℝ) *
              (f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) -
                f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k))) ≤
              -(ε * (t * Real.sin μ)) := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hsecant'
          _ = (4 : ℝ) * (t * (-((ε * Real.sin μ) / 4))) := by ring
      exact le_of_mul_le_mul_left hmul (show (0 : ℝ) < 4 by norm_num)
    -- Multiply the secant estimate by the positive time `t` and rearrange it as an affine drop.
    linarith






/-- Helper for Chapter02 Theorem 2.5.4: a shifted good-prefix family seeded near `0` has a
well-defined `sSup` endpoint, and every strict-left scalar below that endpoint is already covered
by an earlier verified prefix. -/
lemma shiftedGoodPrefixSupData
    {x0 : E}
    (ray : ℝ → E)
    {b : ℝ}
    (hzero : ray 0 ∈ initialSublevelSet f x0)
    (hb_pos : 0 < b)
    (hseed :
      ∃ η > 0, ∀ t ∈ Set.Ioc (0 : ℝ) (min b η), ray t ∈ initialSublevelSet f x0) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) b,
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) b ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β, ray t ∈ initialSublevelSet f x0} ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ → ray t ∈ initialSublevelSet f x0 := by
  let Good : ℝ → Prop := fun β ↦
    β ∈ Set.Icc (0 : ℝ) b ∧
      ∀ t ∈ Set.Icc (0 : ℝ) β, ray t ∈ initialSublevelSet f x0
  let S : Set ℝ := {β : ℝ | Good β}
  rcases hseed with ⟨η, hη_pos, hη⟩
  let δ : ℝ := min b (η / 2)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hb_pos (by positivity)
  have hδ_good : Good δ := by
    refine ⟨⟨hδ_pos.le, min_le_left _ _⟩, ?_⟩
    intro t ht
    by_cases ht_zero : t = 0
    · -- The shifted base point itself is already known good.
      simpa [ht_zero] using hzero
    · -- Any positive time below `δ` stays inside the seeded right-neighborhood.
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
      have ht_le_seed : t ≤ min b η := by
        exact le_trans ht.2 <| by
          dsimp [δ]
          apply min_le_min_left
          linarith
      exact hη t ⟨ht_pos, ht_le_seed⟩
  have hGood_nonempty : ∃ β : ℝ, Good β := ⟨δ, hδ_good⟩
  have hS_nonempty : S.Nonempty := by
    exact ⟨δ, by simpa [S] using hδ_good⟩
  have hS_bdd : BddAbove S := by
    refine ⟨b, ?_⟩
    intro β hβS
    exact (show Good β from by simpa [S] using hβS).1.2
  let τ : ℝ := sSup S
  have hτ_pos : 0 < τ := by
    have hδ_le_τ : δ ≤ τ := by
      exact le_csSup hS_bdd (by simpa [S, τ] using hδ_good)
    exact lt_of_lt_of_le hδ_pos hδ_le_τ
  have hτ_le : τ ≤ b := by
    exact csSup_le hS_nonempty fun β hβS ↦ (show Good β from by simpa [S] using hβS).1.2
  have hGood_prefix :
      ∀ ⦃β t : ℝ⦄, Good β → t ∈ Set.Icc (0 : ℝ) β → ray t ∈ initialSublevelSet f x0 := by
    intro β t hβ ht
    exact hβ.2 t ht
  have hleft :
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ → ray t ∈ initialSublevelSet f x0 := by
    intro t ht ht_lt
    -- Every strict-left point is captured by one earlier good prefix below the `sSup`.
    exact goodPrefixMemOfLtCsSup x0 ray Good hGood_nonempty hGood_prefix ht.1 <| by
      simpa [S, τ] using ht_lt
  refine ⟨τ, ⟨hτ_pos, hτ_le⟩, ?_, hleft⟩
  change τ = sSup S
  rfl

/-- Helper for Chapter02 Theorem 2.5.4: if the shifted `sSup` endpoint were already strictly
below the initial level, the good prefix could be extended past that endpoint, contradicting the
choice of the supremum or the bad target itself. -/
lemma shiftedGoodPrefixEndpoint_not_lt_initial
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ a δloc s τ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (ha_le : a ≤ αbar)
    (hs : s ∈ Set.Ioc γ (min a (γ + δloc)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (s - γ))
    (hτ_eq : τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) (s - γ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) β,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hleft :
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hs_bad :
      A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ¬ f (A k + (γ + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let ray : ℝ → E := fun t ↦ A k + (γ + t) • u
  let Good : ℝ → Prop := fun β ↦
    β ∈ Set.Icc (0 : ℝ) (s - γ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) β, ray t ∈ initialSublevelSet f A.x0
  let S : Set ℝ := {β : ℝ | Good β}
  intro hτ_lt_initial
  have hτ_mem : ray τ ∈ initialSublevelSet f A.x0 := by
    exact mem_initialSublevelSet.mpr hτ_lt_initial.le
  have hS_bdd : BddAbove S := by
    refine ⟨s - γ, ?_⟩
    intro β hβS
    exact (show Good β from by simpa [S] using hβS).1.2
  rcases eq_or_lt_of_le hτ.2 with hτ_eq_target | hτ_lt_target
  · -- If the supremum already equals the bad target, strict slack makes the target good.
    have hγτ_eq_s : γ + τ = s := by
      linarith
    have hs_mem : A k + s • u ∈ initialSublevelSet f A.x0 := by
      simpa [ray, u, hγτ_eq_s] using hτ_mem
    exact hs_bad (by simpa [u] using hs_mem)
  · have hs_le_a : s ≤ a := le_trans hs.2 (min_le_left _ _)
    have hγτ : γ + τ ∈ Set.Icc (0 : ℝ) αbar := by
      refine ⟨add_nonneg hγ.1 hτ.1.le, ?_⟩
      have hγτ_le_s : γ + τ ≤ s := by linarith
      exact le_trans hγτ_le_s (le_trans hs_le_a ha_le)
    have hγτ_lt_a : γ + τ < a := by
      have hγτ_lt_s : γ + τ < s := by linarith
      exact lt_of_lt_of_le hγτ_lt_s hs_le_a
    obtain ⟨η, hη_pos, hη_extend⟩ :=
      goldsteinGoodPointExtendsRightBeforeCap
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hγτ hτ_mem hγτ_lt_a ha_le
    let β : ℝ := min (s - γ) (τ + η / 2)
    have hβ_gt : τ < β := by
      dsimp [β]
      refine lt_min hτ_lt_target ?_
      linarith
    have hβ_good : Good β := by
      refine ⟨⟨(lt_of_le_of_lt hτ.1.le hβ_gt).le, min_le_left _ _⟩, ?_⟩
      intro t ht
      by_cases ht_le_τ : t ≤ τ
      · rcases lt_or_eq_of_le ht_le_τ with ht_lt | ht_eq
        · exact hleft t ⟨ht.1, ht_le_τ⟩ ht_lt
        · simpa [ray, ht_eq] using hτ_mem
      · have ht_gt_τ : τ < t := lt_of_not_ge ht_le_τ
        have hβ_le_shift : β ≤ τ + η := by
          dsimp [β]
          exact le_trans (min_le_right _ _) <| by linarith
        have ht_shift :
            γ + t ∈ Set.Ioc (γ + τ) (min a (γ + τ + η)) := by
          refine ⟨by linarith, ?_⟩
          refine le_min ?_ ?_
          · have ht_le_s : γ + t ≤ s := by
              have ht_le_target : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
              linarith
            exact le_trans ht_le_s hs_le_a
          · have ht_le_shift : t ≤ τ + η := le_trans ht.2 hβ_le_shift
            linarith
        -- The pointwise extension at the strict endpoint pushes the prefix beyond `τ`.
        simpa [ray, u, add_assoc, add_left_comm, add_comm] using hη_extend (γ + t) ht_shift
    have hβ_le_τ : β ≤ τ := by
      rw [hτ_eq]
      exact le_csSup hS_bdd (by simpa [S, Good, ray] using hβ_good)
    exact (not_lt_of_ge hβ_le_τ hβ_gt).elim

/-- Helper for Chapter02 Theorem 2.5.4: every strict-left point below the shifted good-prefix
`sSup` already lies strictly below the initial objective level. -/
lemma shiftedPrefixStrictSlack_lt_initial
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ a δloc s τ : ℝ}
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (ha_le : a ≤ αbar)
    (hs : s ∈ Set.Ioc γ (min a (γ + δloc)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (s - γ))
    (hleft :
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Ioo (0 : ℝ) τ,
      f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  intro t ht
  have ht_lt_delta : t < δloc := by
    have hs_le_shift : s ≤ γ + δloc := le_trans hs.2 (min_le_right a (γ + δloc))
    have hs_gap_le : s - γ ≤ δloc := by
      linarith
    have ht_lt_target : t < s - γ := lt_of_lt_of_le ht.2 hτ.2
    exact lt_of_lt_of_le ht_lt_target hs_gap_le
  have hsegment_t :
      ∀ r ∈ Set.Icc (0 : ℝ) t,
        A k + (γ + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro r hr
    exact hleft r ⟨hr.1, le_trans hr.2 ht.2.le⟩ (lt_of_le_of_lt hr.2 ht.2)
  have hbarrier :
      f (A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)) ≤
        f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - t * ((ε * Real.sin μ) / 4) := by
    -- Restrict the shifted good prefix to the current strict-left time `t`.
    exact shiftedNormalizedRayAffineBarrierOnGoodPrefix
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec hδloc_spec
      hkε hγ hy ht_lt_delta hsegment_t t ⟨ht.1.le, le_rfl⟩
  have hy_le : f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) ≤ f A.x0 := mem_initialSublevelSet.mp hy
  have hquarter_pos : 0 < (ε * Real.sin μ) / 4 := by positivity
  have hdrop_pos : 0 < t * ((ε * Real.sin μ) / 4) := mul_pos ht.1 hquarter_pos
  -- The affine barrier gives a quantitative drop from the shifted base point, which is already
  -- below or equal to the initial level.
  have hstrict_rhs :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - t * ((ε * Real.sin μ) / 4) < f A.x0 := by
    linarith
  exact lt_of_le_of_lt hbarrier hstrict_rhs

/-- Helper for Chapter02 Theorem 2.5.4: once a shifted normalized-ray point is already inside
the initial sublevel set and lies strictly below the initial objective level, continuity of the
scalar ray profile keeps a short right neighborhood inside the same sublevel set. -/
lemma shiftedStrictSlackRightNeighborhood
    (A : InexactLineSearchMethod f g)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    {k : ℕ}
    {γ τ : ℝ}
    (hτ_mem :
      A k + (γ + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_lt_initial :
      f (A k + (γ + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0) :
    ∃ η > 0, ∀ t ∈ Set.Icc τ (τ + η),
      A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let ray : ℝ → E := fun t ↦ A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k)
  have hGradAt : HasGradientVectorAt f (g (ray τ)) (ray τ) := by
    simpa [ray] using h_hasGradient (ray τ) hτ_mem
  have hcont : ContinuousAt (fun t : ℝ ↦ f (ray t)) τ := by
    have hRayDiff : DifferentiableAt ℝ ray τ := by
      -- The shifted scalar ray is an affine map of the step parameter.
      dsimp [ray]
      exact
        ((((hasDerivAt_id' τ).const_add γ).smul_const ((‖A.d k‖)⁻¹ • A.d k)).const_add
          (A k)).differentiableAt
    have hfdiff : DifferentiableAt ℝ f (ray τ) := hGradAt.hasFDerivAt.differentiableAt
    -- Compose the ambient differentiability at the shifted endpoint with the scalar ray.
    exact (hfdiff.comp τ hRayDiff).continuousAt
  let T : Set ℝ := Set.Iio (f A.x0)
  have hT_mem : T ∈ nhds (f (ray τ)) := by
    -- The strict endpoint inequality puts the scalar value in an open sublevel neighborhood.
    simpa [ray, T] using isOpen_Iio.mem_nhds hτ_lt_initial
  have hpre : (fun t : ℝ ↦ f (ray t)) ⁻¹' T ∈ nhds τ := by
    -- Pull that open scalar neighborhood back along the continuous shifted ray profile.
    exact hcont.preimage_mem_nhds hT_mem
  rcases Metric.mem_nhds_iff.mp hpre with ⟨η, hη_pos, hη_subset⟩
  refine ⟨η / 2, by positivity, ?_⟩
  intro t ht
  have ht_ball : t ∈ Metric.ball τ η := by
    -- The halved interval stays inside the metric neighborhood produced by continuity.
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    nlinarith [ht.1, ht.2, hη_pos]
  have ht_memT : t ∈ (fun t : ℝ ↦ f (ray t)) ⁻¹' T := hη_subset ht_ball
  -- Membership in the pulled-back open sublevel neighborhood gives the desired set inclusion.
  exact mem_initialSublevelSet.mpr <| le_of_lt <| by simpa [ray, T] using ht_memT

/-- Helper for Chapter02 Theorem 2.5.4: once a shifted prefix from a strict-good base point is
verified up to a positive endpoint shorter than the quarter-gap radius, the affine barrier keeps
that endpoint strictly below the initial objective level. -/
lemma shiftedGoodPrefixEndpoint_strictSlack_lt_initial
    (A : InexactLineSearchMethod f g)
    (μ αbar ε δloc : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {γ b : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy :
      A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hy_lt_initial :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hb : b ∈ Set.Ioo (0 : ℝ) δloc)
    (hsegment :
      ∀ t ∈ Set.Icc (0 : ℝ) b,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    f (A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  have hbarrier :
      f (A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k)) ≤
        f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - b * ((ε * Real.sin μ) / 4) := by
    -- Reuse the shifted affine barrier at the concrete endpoint `b`.
    exact shiftedNormalizedRayAffineBarrierOnGoodPrefix
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hαbar_spec hδloc_spec
      hkε hγ hy hb.2 hsegment b ⟨hb.1.le, le_rfl⟩
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hquarter_pos : 0 < (ε * Real.sin μ) / 4 := by
    positivity
  have hdrop_pos : 0 < b * ((ε * Real.sin μ) / 4) := by
    exact mul_pos hb.1 hquarter_pos
  -- The endpoint inherits the base strict slack together with the affine drop along the prefix.
  have hstrict_rhs :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) - b * ((ε * Real.sin μ) / 4) < f A.x0 := by
    linarith
  exact lt_of_le_of_lt hbarrier hstrict_rhs

/-- Helper for Chapter02 Theorem 2.5.4: any shifted good endpoint whose whole left prefix is
verified inherits strict endpoint slack, hence extends to a short right interval before a chosen
cap. -/
lemma shiftedStrictGoodPointExtendsRightBeforeCap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε δloc : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {γ b cap : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) αbar)
    (hy :
      A k + γ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hy_lt_initial :
      f (A k + γ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hb : b ∈ Set.Icc (0 : ℝ) cap)
    (hb_lt_delta : b < δloc)
    (hsegment :
      ∀ t ∈ Set.Icc (0 : ℝ) b,
        A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∃ η > 0, ∀ t ∈ Set.Ioc b (min cap (b + η)),
      A k + (γ + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hb_mem :
      A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    exact hsegment b ⟨hb.1, le_rfl⟩
  have hb_lt_initial :
      f (A k + (γ + b) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    by_cases hb_zero : b = 0
    · -- At the left endpoint, reuse the seed strict slack directly.
      simpa [hb_zero] using hy_lt_initial
    · have hb_pos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb_zero)
      -- Away from the seed, the verified prefix gives the endpoint its own strict slack.
      exact shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hγ hy hy_lt_initial ⟨hb_pos, hb_lt_delta⟩ hsegment
  obtain ⟨η, hη_pos, hη_extend⟩ :=
    shiftedStrictSlackRightNeighborhood A h_hasGradient hb_mem hb_lt_initial
  refine ⟨η, hη_pos, ?_⟩
  intro t ht
  -- Intersect the local strict-right neighborhood with the external cap.
  exact hη_extend t ⟨ht.1.le, le_trans ht.2 (min_le_right _ _)⟩

/-- Helper for Chapter02 Theorem 2.5.4: translate the strict-good seed extension from the
absolute coordinate interval `(γ, min a (γ + η)]` to the local shifted ray interval
`(0, min (s - γ) η]`. -/
lemma strictGoodSeedNeighborhoodToLocalSeed
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {γ a η s δloc : ℝ}
    (hη_extend :
      ∀ s' ∈ Set.Ioc γ (min a (γ + η)),
        A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hs : s ∈ Set.Ioc γ (min a (γ + δloc / 2))) :
    ∀ r ∈ Set.Ioc (0 : ℝ) (min (s - γ) η),
      A k + (γ + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro r hr
  have hs_le_a : s ≤ a := le_trans hs.2 (min_le_left _ _)
  have hr_abs :
      γ + r ∈ Set.Ioc γ (min a (γ + η)) := by
    refine ⟨by simpa using add_lt_add_left hr.1 γ, le_min ?_ ?_⟩
    · have hr_le_s : r ≤ s - γ := le_trans hr.2 (min_le_left _ _)
      linarith
    · have hr_le_η : r ≤ η := le_trans hr.2 (min_le_right _ _)
      linarith
  -- Re-express the local shifted parameter `r` in the absolute coordinate system at `γ`.
  simpa [add_assoc, add_left_comm, add_comm] using hη_extend (γ + r) hr_abs

/-- Helper for Chapter02 Theorem 2.5.4: after reseeding the shifted ray at a strict-good point
`γ + β`, the remaining cap-reaching step is to show that the seeded right neighborhood propagates
all the way to each target inside the fixed half-radius cap `(0, min (c - β) (δloc / 2)]`. -/
lemma strictGoodSeedMidpointData
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ c β δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hγc_le : γ + c ≤ αbar)
    (hγβ : γ + β ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hβc : β ∈ Set.Ioo (0 : ℝ) c)
    (hseed_local :
      ∃ ηβ > 0, ∀ r ∈ Set.Ioc (0 : ℝ) (min (c - β) ηβ),
        A k + ((γ + β) + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) (min (c - β) (δloc / 2)))
    (hs_bad :
      A k + ((γ + β) + r) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ τ βmid,
      τ ∈ Set.Ioc (0 : ℝ) r ∧
      τ = sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) r ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ρ,
          A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + ((γ + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      f (A k + ((γ + β) + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      ∃ ηmid > 0, ∀ t ∈ Set.Ioc βmid (min r (βmid + ηmid)),
        A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let ray0 : ℝ → E := fun t ↦ A k + ((γ + β) + t) • u
  have hr_le_gap : r ≤ c - β := le_trans hr.2 (min_le_left _ _)
  have hr_le_half : r ≤ δloc / 2 := le_trans hr.2 (min_le_right _ _)
  have hseed_local_r :
      ∃ η0 > 0, ∀ t ∈ Set.Ioc (0 : ℝ) (min r η0), ray0 t ∈ initialSublevelSet f A.x0 := by
    rcases hseed_local with ⟨η0, hη0_pos, hη0_local⟩
    refine ⟨η0, hη0_pos, ?_⟩
    intro t ht
    have ht' : t ∈ Set.Ioc (0 : ℝ) (min (c - β) η0) := by
      refine ⟨ht.1, le_min ?_ ?_⟩
      · exact le_trans (le_trans ht.2 (min_le_left _ _)) hr_le_gap
      · exact le_trans ht.2 (min_le_right _ _)
    exact hη0_local t ht'
  have hzero : ray0 0 ∈ initialSublevelSet f A.x0 := by
    -- The reseeded local ray starts at the strict-good seed `γ + β`.
    simpa [ray0, u] using hseed_mem
  rcases shiftedGoodPrefixSupData (f := f) (x0 := A.x0) ray0 hzero hr.1 hseed_local_r with
    ⟨τ, hτ, hτ_eq, hleft⟩
  have htarget_abs :
      γ + β + r ∈ Set.Ioc (γ + β) (min (γ + c) (γ + β + δloc)) := by
    refine ⟨by linarith [hr.1], le_min ?_ ?_⟩
    · linarith
    · linarith
  have htarget_gap : γ + β + r - (γ + β) = r := by
    ring
  have hτ_abs : τ ∈ Set.Ioc (0 : ℝ) (γ + β + r - (γ + β)) := by
    simpa [htarget_gap] using hτ
  have hτ_eq_abs :
      τ = sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) (γ + β + r - (γ + β)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ρ,
          A k + (γ + β + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
    simpa [htarget_gap, ray0, u, add_assoc, add_left_comm, add_comm] using hτ_eq
  have hτ_not_lt_initial :
      ¬ f (ray0 τ) < f A.x0 := by
    -- The assumed bad target prevents the first-bad-time endpoint from already having strict slack.
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using
      shiftedGoodPrefixEndpoint_not_lt_initial
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hγβ hseed_mem hγc_le htarget_abs hτ_abs hτ_eq_abs
        (by
          intro t ht ht_lt
          simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hleft t ht ht_lt)
        hs_bad
  let βcut : ℝ := max (τ / 2) (τ - δloc / 2)
  have hβcut_lt_τ : βcut < τ := by
    -- Choose a midpoint that is both left of `τ` and within the half-radius window.
    dsimp [βcut]
    rw [max_lt_iff]
    constructor
    · nlinarith [hτ.1]
    · linarith [hδloc_pos]
  obtain ⟨βmid, hβcut_lt, hβmid_lt_τ⟩ := exists_between hβcut_lt_τ
  have hβmid_pos : 0 < βmid := by
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβcut_lt
    linarith [hτ.1]
  have hβmid_lt_delta : βmid < δloc := by
    linarith [hβmid_lt_τ, hτ.2, hr_le_half]
  have hβ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid, ray0 t ∈ initialSublevelSet f A.x0 := by
    intro t ht
    exact hleft t ⟨ht.1, le_trans ht.2 hβmid_lt_τ.le⟩ (lt_of_le_of_lt ht.2 hβmid_lt_τ)
  have hβ_lt_initial :
      f (ray0 βmid) < f A.x0 := by
    -- The midpoint inherits strict slack from the original strict-good seed across the short prefix.
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hγβ hseed_mem hseed_lt_initial ⟨hβmid_pos, hβmid_lt_delta⟩
        (by
          intro t ht
          simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβ_prefix t ht)
  obtain ⟨ηmid, hηmid_pos, hηmid_extend⟩ :=
    shiftedStrictGoodPointExtendsRightBeforeCap
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hγβ hseed_mem hseed_lt_initial
      ⟨hβmid_pos.le, le_trans hβmid_lt_τ.le hτ.2⟩ hβmid_lt_delta
      (by
        intro t ht
        simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβ_prefix t ht)
  refine ⟨τ, βmid, hτ, hτ_eq, ?_, hτ_not_lt_initial, ?_, ?_, hβ_lt_initial, ?_⟩
  · intro t ht ht_lt
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hleft t ht ht_lt
  · exact ⟨hβcut_lt, hβmid_lt_τ⟩
  · intro t ht
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβ_prefix t ht
  · refine ⟨ηmid, hηmid_pos, ?_⟩
    intro t ht
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hηmid_extend t ht

/-- Helper for Chapter02 Theorem 2.5.4: translate the midpoint-seeded right neighborhood from
the original shifted coordinate `t` to the post-midpoint local coordinate `q`. -/
lemma postMidpointNeighborhoodToLocalSeed
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {γ β τ βmid cap ηmid : ℝ}
    (hτ_le_cap : τ ≤ cap)
    (hηmid_extend :
      ∀ t ∈ Set.Ioc βmid (min cap (βmid + ηmid)),
        A k + ((γ + β) + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) ηmid),
      A k + (((γ + β) + βmid) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro q hq
  have hq_abs : βmid + q ∈ Set.Ioc βmid (min cap (βmid + ηmid)) := by
    refine ⟨by linarith [hq.1], le_min ?_ ?_⟩
    · have hq_le_gap : q ≤ τ - βmid := le_trans hq.2 (min_le_left _ _)
      linarith
    · have hq_le_eta : q ≤ ηmid := le_trans hq.2 (min_le_right _ _)
      linarith
  -- Re-express the post-midpoint local coordinate as an absolute shifted parameter on the
  -- original reseeded ray.
  simpa [add_assoc, add_left_comm, add_comm] using hηmid_extend (βmid + q) hq_abs







lemma seededPrefixFirstBadTimeData
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs gap δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hseed_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hgap_bad :
      A k + (seedAbs + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ τ βmid,
      τ ∈ Set.Ioc (0 : ℝ) gap ∧
      τ = sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ρ,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      ∃ ηmid > 0, ∀ t ∈ Set.Ioc βmid (min gap (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let ray0 : ℝ → E := fun t ↦ A k + (seedAbs + t) • u
  have hzero : ray0 0 ∈ initialSublevelSet f A.x0 := by
    -- The local ray starts at the given strict-good seed.
    simpa [ray0, u] using hseed_mem
  rcases shiftedGoodPrefixSupData (f := f) (x0 := A.x0) ray0 hzero hgap.1 hseed_local with
    ⟨τ, hτ, hτ_eq, hleft⟩
  have htarget_abs :
      seedAbs + gap ∈ Set.Ioc seedAbs (min αbar (seedAbs + δloc)) := by
    constructor
    · linarith [hgap.1]
    · refine le_min hcap_le_alpha ?_
      linarith [hgap.2]
  have htarget_gap : seedAbs + gap - seedAbs = gap := by
    ring
  have hτ_abs : τ ∈ Set.Ioc (0 : ℝ) (seedAbs + gap - seedAbs) := by
    -- Rewrite the first-bad-time cap in the absolute-coordinate form expected by the endpoint
    -- obstruction lemma.
    simpa [htarget_gap] using hτ
  have hτ_not_lt_initial :
      ¬ f (ray0 τ) < f A.x0 := by
    -- The bad cap prevents the first-bad-time endpoint from already having strict slack.
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using
      shiftedGoodPrefixEndpoint_not_lt_initial
        A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hseedAbs hseed_mem (le_rfl : αbar ≤ αbar) htarget_abs hτ_abs
        (by simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hτ_eq)
        (by
          intro t ht ht_lt
          simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hleft t ht ht_lt)
        hgap_bad
  let βcut : ℝ := max (τ / 2) (τ - δloc / 2)
  have hβcut_lt_τ : βcut < τ := by
    -- Choose a midpoint left of `τ` but within the half-radius window.
    dsimp [βcut]
    rw [max_lt_iff]
    constructor
    · nlinarith [hτ.1]
    · linarith [hδloc_pos]
  obtain ⟨βmid, hβcut_lt, hβmid_lt_τ⟩ := exists_between hβcut_lt_τ
  have hβmid_pos : 0 < βmid := by
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβcut_lt
    linarith [hτ.1]
  have hβmid_lt_delta : βmid < δloc := by
    linarith [hβmid_lt_τ, hτ.2, hgap.2]
  have hβmid_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid, ray0 t ∈ initialSublevelSet f A.x0 := by
    intro t ht
    exact hleft t ⟨ht.1, le_trans ht.2 hβmid_lt_τ.le⟩ (lt_of_le_of_lt ht.2 hβmid_lt_τ)
  have hβmid_lt_initial :
      f (ray0 βmid) < f A.x0 := by
    -- The original strict-good seed transfers strict slack to the midpoint endpoint.
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial ⟨hβmid_pos, hβmid_lt_delta⟩
        (by
          intro t ht
          simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβmid_prefix t ht)
  obtain ⟨ηmid, hηmid_pos, hηmid_extend⟩ :=
    shiftedStrictGoodPointExtendsRightBeforeCap
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial
      ⟨hβmid_pos.le, le_trans hβmid_lt_τ.le hτ.2⟩ hβmid_lt_delta
      (by
        intro t ht
        simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβmid_prefix t ht)
  refine ⟨τ, βmid, hτ, ?_, ?_, hτ_not_lt_initial, ⟨hβcut_lt, hβmid_lt_τ⟩, ?_,
    hβmid_lt_initial, ηmid, hηmid_pos, ?_⟩
  · simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hτ_eq
  · intro t ht ht_lt
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hleft t ht ht_lt
  · intro t ht
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hβmid_prefix t ht
  · intro t ht
    simpa [ray0, u, add_assoc, add_left_comm, add_comm] using hηmid_extend t ht

/-- Helper for Chapter02 Theorem 2.5.4: midpoint data in the standard interval
`Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ` forces the residual span `τ - βmid`
to lie in the strict short half-radius cap `Set.Ioo (0 : ℝ) (δloc / 2)`. -/
lemma midpointResidualGap_mem_shortCap
    {τ βmid δloc : ℝ}
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ) :
    τ - βmid ∈ Set.Ioo (0 : ℝ) (δloc / 2) := by
  constructor
  · -- The midpoint sits strictly to the left of `τ`, so the residual span is positive.
    linarith [hβmid.2]
  · -- The midpoint also lies to the right of `τ - δloc / 2`, forcing the residual span to
    -- stay below the half-radius cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith

/-- Helper for Chapter02 Theorem 2.5.4: a strict-good local seed together with a seeded right
neighborhood should force the whole remaining half-radius cap point back into the initial
sublevel set. This is the primitive local cap-reaching owner. -/
lemma secondPackageGap_mem_halfRadiusCap
    {seedMid gap τ₂ βmid₂ δloc : ℝ}
    (hτ₂_eq_cap : τ₂ = gap)
    (hβmid₂ : βmid₂ ∈ Set.Ioo (max (τ₂ / 2) (τ₂ - δloc / 2)) τ₂) :
    gap ∈ Set.Ioc βmid₂
      (min ((seedMid + gap) - seedMid) (βmid₂ + δloc / 2)) := by
  have hs_sub : (seedMid + gap) - seedMid = gap := by ring
  have hβmid₂_lt_gap : βmid₂ < gap := by
    -- The equality branch identifies the second bad-time endpoint with the cap `gap`.
    simpa [hτ₂_eq_cap] using hβmid₂.2
  refine ⟨hβmid₂_lt_gap, ?_⟩
  refine le_min ?_ ?_
  · simpa [hs_sub]
  · have hgap_minus_lt_beta : gap - δloc / 2 < βmid₂ := by
      -- The midpoint lies to the right of the half-radius cutoff `gap - δloc / 2`.
      have hτ₂_minus_lt_beta : τ₂ - δloc / 2 < βmid₂ :=
        lt_of_le_of_lt (le_max_right _ _) hβmid₂.1
      simpa [hτ₂_eq_cap] using hτ₂_minus_lt_beta
    linarith

/-- Helper for Chapter02 Theorem 2.5.4: when the second first-bad-time package reaches the full
residual cap `gap`, reseeding at the midpoint `seedMid + βmid₂` turns the equality branch into a
strictly smaller bad-cap package with the same bad endpoint. -/
lemma reseededBadCapDataOfEqCapCase
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedMid gap δloc τ₂ βmid₂ η₂ : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_cap_le_alpha : seedMid + gap ≤ αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ₂ : τ₂ ∈ Set.Ioc (0 : ℝ) gap)
    (hτ₂_eq_cap : τ₂ = gap)
    (hβmid₂ : βmid₂ ∈ Set.Ioo (max (τ₂ / 2) (τ₂ - δloc / 2)) τ₂)
    (hβmid₂_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid₂,
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid₂_lt_initial :
      f (A k + (seedMid + βmid₂) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hη₂_pos : 0 < η₂)
    (hη₂_extend :
      ∀ t ∈ Set.Ioc βmid₂ (min gap (βmid₂ + η₂)),
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_bad :
      A k + (seedMid + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    seedMid + βmid₂ ∈ Set.Icc (0 : ℝ) αbar ∧
      (seedMid + βmid₂) + (gap - βmid₂) ≤ αbar ∧
      A k + (seedMid + βmid₂) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + (seedMid + βmid₂) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      gap - βmid₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (gap - βmid₂) η),
        A k + ((seedMid + βmid₂) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
          initialSublevelSet f A.x0) ∧
      A k + ((seedMid + βmid₂) + (gap - βmid₂)) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hβmid₂_pos : 0 < βmid₂ := by
    -- The midpoint sits strictly to the right of `τ₂ / 2`, hence in particular it is positive.
    have hτ₂_half_lt_beta : τ₂ / 2 < βmid₂ := lt_of_le_of_lt (le_max_left _ _) hβmid₂.1
    linarith [hτ₂.1]
  have hβmid₂_lt_gap : βmid₂ < gap := by
    -- The equality branch identifies the second bad-time endpoint with the cap `gap`.
    simpa [hτ₂_eq_cap] using hβmid₂.2
  have hseedMid_beta_mem : seedMid + βmid₂ ∈ Set.Icc (0 : ℝ) αbar := by
    -- The reseeded midpoint stays inside the same admissible `αbar`-segment.
    refine ⟨add_nonneg hseedMid.1 hβmid₂_pos.le, ?_⟩
    linarith [hseedMid_cap_le_alpha, hβmid₂_lt_gap.le]
  have hresidual_gap :
      gap - βmid₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The midpoint residual span is the smaller half-radius cap produced by the equality branch.
    have hshort : τ₂ - βmid₂ ∈ Set.Ioo (0 : ℝ) (δloc / 2) :=
      midpointResidualGap_mem_shortCap hβmid₂
    refine ⟨?_, ?_⟩
    · simpa [hτ₂_eq_cap] using hshort.1
    · simpa [hτ₂_eq_cap] using hshort.2.le
  have hseedMid_beta_cap_le_alpha : (seedMid + βmid₂) + (gap - βmid₂) ≤ αbar := by
    -- The reseeded cap still lands at the original absolute endpoint `seedMid + gap`.
    have hrewrite : (seedMid + βmid₂) + (gap - βmid₂) = seedMid + gap := by
      ring
    rw [hrewrite]
    exact hseedMid_cap_le_alpha
  have hη₂_extend0 :
      ∀ t ∈ Set.Ioc βmid₂ (min gap (βmid₂ + η₂)),
        A k + ((seedMid + 0) + t) • u ∈ initialSublevelSet f A.x0 := by
    intro t ht
    simpa [u, add_assoc, add_left_comm, add_comm] using hη₂_extend t ht
  have hreseeded_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (gap - βmid₂) η),
        A k + ((seedMid + βmid₂) + q) • u ∈ initialSublevelSet f A.x0 := by
    -- Translate the midpoint-seeded neighborhood to the reseeded local coordinate at `βmid₂`.
    refine ⟨η₂, hη₂_pos, ?_⟩
    intro q hq
    simpa [u, add_assoc, add_left_comm, add_comm] using
      postMidpointNeighborhoodToLocalSeed
        (A := A) (k := k) (γ := seedMid) (β := 0) (τ := gap) (βmid := βmid₂)
        (cap := gap) (ηmid := η₂) (le_rfl : gap ≤ gap) hη₂_extend0 q hq
  have hendpoint_bad_reseeded :
      A k + ((seedMid + βmid₂) + (gap - βmid₂)) • u ∉ initialSublevelSet f A.x0 := by
    -- The bad absolute endpoint is unchanged after the reseeding rewrite.
    have hrewrite : (seedMid + βmid₂) + (gap - βmid₂) = seedMid + gap := by
      ring
    simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_bad
  refine ⟨hseedMid_beta_mem, hseedMid_beta_cap_le_alpha, ?_, ?_, hresidual_gap,
    hreseeded_local, hendpoint_bad_reseeded⟩
  · -- The midpoint package already certifies the reseeded base point itself.
    simpa [u, add_assoc, add_left_comm, add_comm] using hβmid₂_prefix βmid₂ ⟨hβmid₂_pos.le, le_rfl⟩
  · -- The midpoint strict slack becomes the strict slack of the reseeded seed.
    simpa [u, add_assoc, add_left_comm, add_comm] using hβmid₂_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: the equality branch reseeding can be repackaged as a
strictly smaller bad-cap package with the same bad absolute endpoint. -/
lemma strictSlackEqCapCreatesSmallerBadCapPackage
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedMid gap δloc τ₂ βmid₂ η₂ : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_cap_le_alpha : seedMid + gap ≤ αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ₂ : τ₂ ∈ Set.Ioc (0 : ℝ) gap)
    (hτ₂_eq_cap : τ₂ = gap)
    (hβmid₂ : βmid₂ ∈ Set.Ioo (max (τ₂ / 2) (τ₂ - δloc / 2)) τ₂)
    (hβmid₂_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid₂,
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid₂_lt_initial :
      f (A k + (seedMid + βmid₂) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hη₂_pos : 0 < η₂)
    (hη₂_extend :
      ∀ t ∈ Set.Ioc βmid₂ (min gap (βmid₂ + η₂)),
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_bad :
      A k + (seedMid + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ seed' gap',
      seed' ∈ Set.Icc (0 : ℝ) αbar ∧
      seedMid < seed' ∧
      gap' < gap ∧
      seed' + gap' = seedMid + gap ∧
      seed' + gap' ≤ αbar ∧
      A k + seed' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + seed' • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      gap' ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap' η),
        A k + (seed' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      A k + (seed' + gap') • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  obtain ⟨hseedReseeded, hcapReseeded, hseedReseeded_mem, hseedReseeded_lt_initial,
      hgapReseeded, hseedReseeded_local, htargetBadReseeded⟩ :=
    reseededBadCapDataOfEqCapCase
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec
      hkε hδloc_pos hδloc_spec hseedMid hseedMid_cap_le_alpha hseedMid_mem
      hseedMid_lt_initial hgap hτ₂ hτ₂_eq_cap hβmid₂ hβmid₂_prefix
      hβmid₂_lt_initial hη₂_pos hη₂_extend hendpoint_bad
  have hβmid₂_pos : 0 < βmid₂ := by
    -- The equality-branch midpoint remains strictly to the right of the reseeded base point.
    have hτ₂_half_lt_beta : τ₂ / 2 < βmid₂ := lt_of_le_of_lt (le_max_left _ _) hβmid₂.1
    linarith [hτ₂.1]
  refine ⟨seedMid + βmid₂, gap - βmid₂, hseedReseeded, ?_, ?_, ?_, hcapReseeded,
    hseedReseeded_mem, hseedReseeded_lt_initial, hgapReseeded, hseedReseeded_local,
    htargetBadReseeded⟩
  · -- The reseeded midpoint is strictly later than the original seed.
    linarith
  · -- The residual gap strictly shrinks after removing the positive midpoint offset.
    linarith
  · -- The absolute bad endpoint is unchanged by the reseeding arithmetic.
    ring

/-- Helper for Chapter02 Theorem 2.5.4: translate a seeded local neighborhood
`q ∈ Set.Ioc 0 (min gap η)` into the corresponding absolute-coordinate interval
`s' ∈ Set.Ioc seed (min (seed + gap) (seed + η))`. -/
lemma localSeedNeighborhoodToAbsoluteInterval
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed gap η : ℝ}
    (hlocal :
      ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ s' ∈ Set.Ioc seed (min (seed + gap) (seed + η)),
      A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro s' hs'
  have hq :
      s' - seed ∈ Set.Ioc (0 : ℝ) (min gap η) := by
    refine ⟨?_, ?_⟩
    · exact sub_pos.mpr hs'.1
    · refine le_min ?_ ?_
      · have hs'_gap : s' ≤ seed + gap := le_trans hs'.2 (min_le_left _ _)
        linarith
      · have hs'_eta : s' ≤ seed + η := le_trans hs'.2 (min_le_right _ _)
        linarith
  have hs'_rewrite : seed + (s' - seed) = s' := by
    ring
  -- Rewrite the local coordinate back into the requested absolute parameter.
  simpa [hs'_rewrite, add_assoc, add_left_comm, add_comm] using hlocal (s' - seed) hq

/-- Helper for Chapter02 Theorem 2.5.4: if a reseeded smaller bad-cap package has the same bad
absolute endpoint as an outer package, then any strict-left point of the smaller package is an
outer strict-left point after one affine change of coordinates. -/
lemma smallerBadCapPrefixFromOuterPrefix
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed0 seed1 gap gap1 : ℝ}
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) gap, q < gap →
        A k + (seed0 + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed : seed0 < seed1)
    (hendpoint : seed1 + gap1 = seed0 + gap) :
    ∀ q ∈ Set.Icc (0 : ℝ) gap1, q < gap1 →
      A k + (seed1 + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro q hq hq_lt
  have hshift_nonneg : 0 ≤ seed1 - seed0 := sub_nonneg.mpr hseed.le
  have hshift_eq : seed1 - seed0 = gap - gap1 := by
    -- The shared bad endpoint rewrites the new seed shift as the drop in cap length.
    linarith
  have hq_shift_lt_gap : seed1 - seed0 + q < gap := by
    -- Any strict-left point of the smaller package still lies strictly before the outer cap.
    rw [hshift_eq]
    linarith
  have hq_shift : seed1 - seed0 + q ∈ Set.Icc (0 : ℝ) gap := by
    refine ⟨add_nonneg hshift_nonneg hq.1, hq_shift_lt_gap.le⟩
  have htransport :
      A k + (seed0 + (q + (seed1 - seed0))) • ((‖A.d k‖)⁻¹ • A.d k) ∈
        initialSublevelSet f A.x0 := by
    simpa [add_assoc, add_left_comm, add_comm] using
      hleft (seed1 - seed0 + q) hq_shift hq_shift_lt_gap
  have hrewrite : seed0 + (q + (seed1 - seed0)) = seed1 + q := by
    ring
  -- Transport the smaller strict-left point through the outer prefix and rewrite it back.
  simpa [hrewrite] using htransport

/-- Helper for Chapter02 Theorem 2.5.4: a fixed bad endpoint can be repackaged as one strict-good
seed together with its strict-left prefix, one seeded right neighborhood, and the shared bad
endpoint identity `seed + gap = endAbs`. -/
def badSeedPackage
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    (αbar δloc endAbs seed gap : ℝ) : Prop :=
  seed ∈ Set.Icc (0 : ℝ) αbar ∧
    gap ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
    seed + gap = endAbs ∧
    A k + seed • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
    f (A k + seed • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
    (∀ q ∈ Set.Icc (0 : ℝ) gap, q < gap →
      A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
    (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
      A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
    A k + (seed + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0

/-- Helper for Chapter02 Theorem 2.5.4: one fixed-endpoint bad package can be advanced to a
later bad seed with the same endpoint and a strictly smaller residual gap. The strict-inner
first-bad-time branch is discharged immediately, so only the equality branch survives. -/
lemma fixedEndpointAdvanceBadSeedOfEqCapCase
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {endAbs δloc seed gap τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hseed : seed ∈ Set.Icc (0 : ℝ) αbar)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hendpoint : seed + gap = endAbs)
    (hseed_mem :
      A k + seed • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seed • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) gap, q < gap →
        A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) gap)
    (hτ_eq_gap : τ = gap)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ t ∈ Set.Ioc βmid (min gap (βmid + ηmid)),
        A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_bad :
      A k + (seed + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ seed' gap',
      badSeedPackage (k := k) A αbar δloc endAbs seed' gap' ∧
      seed < seed' ∧
      gap' < gap ∧
      seed + gap / 2 < seed' := by
  have hgap_half_lt_beta : gap / 2 < βmid := by
    -- The equality-branch midpoint lies strictly to the right of the residual midpoint.
    simpa [hτ_eq_gap] using lt_of_le_of_lt (le_max_left _ _) hβmid.1
  have hβmid_pos : 0 < βmid := by
    linarith [hgap.1, hgap_half_lt_beta]
  obtain ⟨hseedReseeded, hcapReseeded, hseedReseeded_mem, hseedReseeded_lt_initial,
      hgapReseeded, hseedReseeded_local, htargetBadReseeded⟩ :=
    reseededBadCapDataOfEqCapCase
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec
      hkε hδloc_pos hδloc_spec hseed
      (by simpa [hendpoint] using hendAbs_le_alpha) hseed_mem hseed_lt_initial hgap hτ
      hτ_eq_gap hβmid hβmid_prefix hβmid_lt_initial hηmid_pos hηmid_extend hendpoint_bad
  refine ⟨seed + βmid, gap - βmid, ?_, ?_, ?_, ?_⟩
  · refine ⟨hseedReseeded, hgapReseeded, ?_, hseedReseeded_mem, hseedReseeded_lt_initial, ?_,
      hseedReseeded_local, htargetBadReseeded⟩
    · -- The reseeded package preserves the same fixed bad endpoint.
      calc
        (seed + βmid) + (gap - βmid) = seed + gap := by ring
        _ = endAbs := hendpoint
    · -- Transport the outer strict-left prefix to the reseeded same-endpoint package.
      intro q hq hq_lt
      exact smallerBadCapPrefixFromOuterPrefix
        (A := A) (k := k) (seed0 := seed) (seed1 := seed + βmid) (gap := gap)
        (gap1 := gap - βmid) hleft (by linarith) (by ring) q hq hq_lt
  · -- The midpoint reseeding step advances the seed strictly to the right.
    linarith
  · -- The residual gap shrinks once the midpoint offset is removed.
    linarith
  · -- Quantitatively, the new seed lies strictly to the right of the remaining midpoint.
    linarith [hgap_half_lt_beta]

/-- Helper for Chapter02 Theorem 2.5.4: one fixed-endpoint bad package can be advanced to a
later bad seed with the same endpoint and a strictly smaller residual gap. The strict-inner
first-bad-time branch is discharged immediately, so only the equality branch survives. -/
lemma fixedEndpointAdvanceBadSeed
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {endAbs δloc seed gap : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    ∃ seed' gap',
      badSeedPackage (k := k) A αbar δloc endAbs seed' gap' ∧
      seed < seed' ∧
      gap' < gap ∧
      seed + gap / 2 < seed' := by
  rcases hpkg with ⟨hseed, hgap, hendpoint, hseed_mem, hseed_lt_initial, hleft, hseed_local,
    hendpoint_bad⟩
  obtain ⟨τ, βmid, hτ, hτ_eq, hleftτ, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseed (by
        -- The fixed endpoint stays on the admissible short ray.
        simpa [hendpoint] using hendAbs_le_alpha) hseed_mem hseed_lt_initial hgap hseed_local
      hendpoint_bad
  rcases eq_or_lt_of_le hτ.2 with hτ_eq_gap | hτ_lt_gap
  · -- Route correction: isolate the equality branch into its own declaration so the fixed-endpoint
    -- descent proof does not spend one declaration budget on both branches.
    exact fixedEndpointAdvanceBadSeedOfEqCapCase
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hendAbs_le_alpha hseed hgap hendpoint
      hseed_mem hseed_lt_initial hleft hτ hτ_eq_gap hβmid hβmid_prefix
      hβmid_lt_initial hηmid_pos hηmid_extend hendpoint_bad
  · exfalso
    have hτ_prefix :
        ∀ t ∈ Set.Icc (0 : ℝ) τ,
          A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      intro t ht
      -- Every point on the strict-inner branch still lies strictly before the bad cap `gap`.
      exact hleft t ⟨ht.1, le_trans ht.2 hτ_lt_gap.le⟩ (lt_of_le_of_lt ht.2 hτ_lt_gap)
    have hτ_lt_delta : τ < δloc := by
      -- The first-bad-time endpoint remains inside the quarter-gap radius.
      linarith [hτ.2, hgap.2]
    have hτ_lt_initial :
        f (A k + (seed + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
      -- The strict-inner branch would already force strict endpoint slack, contradicting the
      -- defining obstruction of the first-bad-time endpoint.
      exact shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hseed hseed_mem hseed_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
    exact hτ_not_lt_initial hτ_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: a bad-seed package contradicts any proof that its
endpoint already lies in the initial sublevel set. -/
lemma badSeedPackageFalseOfEndpointMem
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc endAbs seed gap : ℝ}
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap)
    (hendpoint_mem :
      A k + (seed + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    False := by
  rcases hpkg with ⟨_, _, _, _, _, _, _, hendpoint_nonmem⟩
  -- The package stores exactly the negation of the endpoint membership we are given here.
  exact hendpoint_nonmem hendpoint_mem

/-- Helper for Chapter02 Theorem 2.5.4: a fixed bad-endpoint package plus the ambient endpoint
bound packages exactly the strict-good local seed data needed by the primitive cap bridge. -/
lemma badSeedPackageLocalCapData
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc endAbs seed gap : ℝ}
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    seed ∈ Set.Icc (0 : ℝ) αbar ∧
      seed + gap ≤ αbar ∧
      A k + seed • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + seed • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      gap ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  rcases hpkg with ⟨hseed, hgap, hendpoint, hseed_mem, hseed_lt_initial, _, hseed_local,
    _⟩
  refine ⟨hseed, ?_, hseed_mem, hseed_lt_initial, hgap, hseed_local⟩
  -- Rewrite the absolute endpoint bound back to the seeded short-cap bound.
  simpa [hendpoint] using hendAbs_le_alpha

/-- Helper for Chapter02 Theorem 2.5.4: a bad-seed package with an admissible absolute endpoint
already satisfies the absolute-coordinate setup needed to specialize any earlier fixed-target
half-radius bridge at `endAbs`. -/
lemma badSeedPackageEndpointBridgeSetup
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc endAbs seed gap : ℝ}
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    seed ∈ Set.Icc (0 : ℝ) αbar ∧
      seed + gap ≤ αbar ∧
      A k + seed • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + seed • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      gap ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ s' ∈ Set.Ioc seed (min endAbs (seed + η)),
        A k + s' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      endAbs ∈ Set.Ioc seed (min endAbs (seed + δloc / 2)) := by
  rcases badSeedPackageLocalCapData (A := A) (k := k) hendAbs_le_alpha hpkg with
    ⟨hseed, hcap_le_alpha, hseed_mem, hseed_lt_initial, hgap, hseed_local⟩
  rcases hseed_local with ⟨η, hη_pos, hη_local⟩
  refine ⟨hseed, hcap_le_alpha, hseed_mem, hseed_lt_initial, hgap, ?_, ?_⟩
  · refine ⟨η, hη_pos, ?_⟩
    intro s' hs'
    rcases hpkg with ⟨_, _, hendpoint, _, _, _, _, _⟩
    have hs'_local : s' ∈ Set.Ioc seed (min (seed + gap) (seed + η)) := by
      simpa [hendpoint] using hs'
    -- Translate the packaged local `q`-neighborhood into absolute coordinates on the ray.
    simpa using
      localSeedNeighborhoodToAbsoluteInterval
        (A := A) (k := k) (seed := seed) (gap := gap) (η := η) hη_local s' hs'_local
  · refine ⟨?_, ?_⟩
    · -- The fixed endpoint lies strictly to the right of the seed because the package gap is
      -- positive.
      rcases hpkg with ⟨_, _, hendpoint, _, _, _, _, _⟩
      linarith [hgap.1, hendpoint]
    · -- The short-cap hypothesis places the endpoint inside the half-radius target interval.
      refine le_min le_rfl ?_
      rcases hpkg with ⟨_, _, hendpoint, _, _, _, _, _⟩
      linarith [hgap.2, hendpoint]

/-- Helper for Chapter02 Theorem 2.5.4: package the shifted local-seed data at the strict-good
interior point `seedAbs + β` for one fixed target `t`. This isolates the arithmetic rewrite from
absolute coordinates to the local coordinate `r = t - β`. -/
lemma shiftedStrictGoodSeedTargetData
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar seedAbs gap β t δloc : ℝ}
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hβ_open : β ∈ Set.Ioo (0 : ℝ) gap)
    (hβ_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) β,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_extend :
      ∃ η > 0, ∀ q ∈ Set.Ioc β (min gap (β + η)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (ht : t ∈ Set.Ioc β (min gap (β + δloc / 2))) :
    (seedAbs + β) ∈ Set.Icc (0 : ℝ) αbar ∧
      A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      t - β ∈ Set.Ioc (0 : ℝ) (min (gap - β) (δloc / 2)) ∧
      ∃ η > 0, ∀ r ∈ Set.Ioc (0 : ℝ) (min (gap - β) η),
        A k + ((seedAbs + β) + r) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The shifted strict-good seed still lies on the admissible short-ray segment.
    constructor
    · linarith [hseedAbs.1, hβ_open.1]
    · linarith [hcap_le_alpha, hβ_open.2.le]
  · -- The original verified prefix already contains the shifted seed point itself.
    exact hβ_prefix β ⟨hβ_open.1.le, le_rfl⟩
  · -- Rewrite the fixed target into the local coordinate system anchored at `β`.
    refine ⟨by linarith [ht.1], le_min ?_ ?_⟩
    · have ht_le_gap : t ≤ gap := le_trans ht.2 (min_le_left _ _)
      linarith
    · have ht_le_shift : t ≤ β + δloc / 2 := le_trans ht.2 (min_le_right _ _)
      linarith
  · rcases hβ_extend with ⟨η, hη_pos, hη_extend⟩
    refine ⟨η, hη_pos, ?_⟩
    intro r hr
    have hr_abs : β + r ∈ Set.Ioc β (min gap (β + η)) := by
      refine ⟨by linarith [hr.1], le_min ?_ ?_⟩
      · have hr_le_gap : r ≤ gap - β := le_trans hr.2 (min_le_left _ _)
        linarith
      · have hr_le_eta : r ≤ η := le_trans hr.2 (min_le_right _ _)
        linarith
    -- Rewrite the local shifted parameter back into the original absolute coordinate `β + r`.
    simpa [add_assoc, add_left_comm, add_comm] using hη_extend (β + r) hr_abs

/-- Helper for Chapter02 Theorem 2.5.4: if the midpoint endpoint `τ` were still inside the
initial sublevel set, the verified left prefix would force strict endpoint slack there as well,
contradicting the midpoint obstruction `hτ_not_lt_initial`. -/
lemma midpointEndpointNonmemOfNonStrictSlack
    (A : InexactLineSearchMethod f g)
    (μ αbar ε δloc : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {seedAbs β τ : ℝ}
    (hseedβ : (seedAbs + β) ∈ Set.Icc (0 : ℝ) αbar)
    (hseedβ_mem :
      A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_lt_initial :
      f (A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_open : τ ∈ Set.Ioo (0 : ℝ) δloc)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + ((seedAbs + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0) :
    A k + ((seedAbs + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  intro hτ_mem
  have hτ_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) τ,
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro q hq
    -- The strict-left prefix already covers every point before `τ`, and the assumed endpoint
    -- membership closes the endpoint case itself.
    rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
    · simpa [hq_eq] using hτ_mem
    · exact hleft q hq hq_lt
  have hτ_lt_initial :
      f (A k + ((seedAbs + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- Once the whole prefix up to `τ` lies in the initial sublevel set, the strict-good seed at
    -- `seedAbs + β` transfers its strict slack to the endpoint `τ`.
    exact shiftedGoodPrefixEndpoint_strictSlack_lt_initial
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedβ hseedβ_mem hβ_lt_initial hτ_open hτ_prefix
  exact hτ_not_lt_initial hτ_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: once the midpoint endpoint `τ` is known to be outside
the initial sublevel set, the midpoint data can be repackaged as one fixed-endpoint bad-seed
package with seed `seedAbs + β` and endpoint `(seedAbs + β) + τ`. -/
lemma midpointTauBadSeedPackage
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs β τ : ℝ}
    (hseedβ : (seedAbs + β) ∈ Set.Icc (0 : ℝ) αbar)
    (hseedβ_mem :
      A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_lt_initial :
      f (A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedβ_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ η),
        A k + ((seedAbs + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_nonmem :
      A k + ((seedAbs + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (((seedAbs + β) + τ)) (seedAbs + β) τ := by
  refine ⟨hseedβ, hτ_short, by ring, hseedβ_mem, hβ_lt_initial, hleft, hseedβ_local,
    ?_⟩
  -- The packaged fixed endpoint is exactly the original midpoint endpoint.
  simpa [add_assoc] using hendpoint_nonmem

/-- Helper for Chapter02 Theorem 2.5.4: once the second first-bad-time branch has already been
reduced to its reseeded local data, that data should be repackaged as the canonical fixed-endpoint
bad-seed package used by the remaining contradiction step. -/
lemma secondEqCapEndpointPackage
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedMid τ₂ : ℝ}
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ₂_short : τ₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft₂ :
      ∀ q ∈ Set.Icc (0 : ℝ) τ₂, q < τ₂ →
        A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hpost_seed₂ :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ₂ η),
        A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint₂_bad :
      A k + (seedMid + τ₂) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (seedMid + τ₂) seedMid τ₂ := by
  -- The equality-branch data already match the fixed-endpoint bad-seed package interface.
  have hseedMid_zero : seedMid + (0 : ℝ) ∈ Set.Icc (0 : ℝ) αbar := by
    simpa using hseedMid
  have hseedMid_zero_mem :
      A k + (seedMid + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    simpa using hseedMid_mem
  have hseedMid_zero_lt_initial :
      f (A k + (seedMid + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    simpa using hseedMid_lt_initial
  have hleft₂_zero :
      ∀ q ∈ Set.Icc (0 : ℝ) τ₂, q < τ₂ →
        A k + ((seedMid + (0 : ℝ)) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
          initialSublevelSet f A.x0 := by
    intro q hq hq_lt
    simpa [add_assoc] using hleft₂ q hq hq_lt
  have hpost_seed₂_zero :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ₂ η),
        A k + ((seedMid + (0 : ℝ)) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
          initialSublevelSet f A.x0 := by
    rcases hpost_seed₂ with ⟨η, hη_pos, hη_mem⟩
    refine ⟨η, hη_pos, ?_⟩
    intro q hq
    simpa [add_assoc] using hη_mem q hq
  have hendpoint₂_bad_zero :
      A k + ((seedMid + (0 : ℝ)) + τ₂) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0 := by
    simpa [add_assoc] using hendpoint₂_bad
  simpa [add_assoc] using
    midpointTauBadSeedPackage
      (A := A) (k := k) (seedAbs := seedMid) (β := 0) (τ := τ₂)
      (hseedβ := hseedMid_zero) (hseedβ_mem := hseedMid_zero_mem)
      (hβ_lt_initial := hseedMid_zero_lt_initial) (hτ_short := hτ₂_short)
      (hleft := hleft₂_zero) (hseedβ_local := hpost_seed₂_zero) hendpoint₂_bad_zero

/-- Helper for Chapter02 Theorem 2.5.4: every fixed-endpoint bad package induces the earlier
shifted good-prefix `sSup` data on the local ray rooted at its seed. -/
lemma fixedEndpointShiftedSupData
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc endAbs seed gap : ℝ}
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) gap,
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  rcases hpkg with ⟨_, hgap, _, hseed_mem, _, _, hseed_local, _⟩
  have hzero :
      A k + (seed + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    simpa using hseed_mem
  -- Reuse the generic shifted-prefix supremum package on the concrete local ray `q ↦ seed + q`.
  simpa using
    shiftedGoodPrefixSupData
      (f := f) (x0 := A.x0)
      (ray := fun q : ℝ ↦
        A k + (seed + q) • ((‖A.d k‖)⁻¹ • A.d k))
      hzero hgap.1 hseed_local

/-- Helper for Chapter02 Theorem 2.5.4: the shifted good-prefix supremum attached to a fixed bad
endpoint can itself be repackaged as a canonical first-bad-time bad package. -/
lemma fixedEndpointSupFirstBadPackage
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {endAbs δloc seed gap : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendAbs_le_alpha : endAbs ≤ αbar)
    (hpkg : badSeedPackage (k := k) A αbar δloc endAbs seed gap) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) gap,
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seed + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      badSeedPackage (k := k) A αbar δloc (seed + τ) seed τ := by
  rcases fixedEndpointShiftedSupData (A := A) (k := k) (hpkg := hpkg) with
    ⟨τ, hτ, hτ_eq, hleftτ⟩
  rcases hpkg with ⟨hseed, hgap, hendpoint, hseed_mem, hseed_lt_initial, hleft_gap, hseed_local,
    hendpoint_bad⟩
  have htarget_abs :
      endAbs ∈ Set.Ioc seed (min αbar (seed + δloc)) := by
    constructor
    · -- The shared bad endpoint lies strictly to the right of the seed because the gap is positive.
      linarith [hgap.1, hendpoint]
    · -- The endpoint stays inside both the admissible short ray and the local quarter-gap bound.
      refine le_min hendAbs_le_alpha ?_
      linarith [hgap.2, hendpoint]
  have hτ_abs : τ ∈ Set.Ioc (0 : ℝ) (endAbs - seed) := by
    -- Rewrite the fixed endpoint back to the local shifted cap used by the bad package.
    have htarget_gap : endAbs - seed = gap := by
      linarith [hendpoint]
    simpa [htarget_gap] using hτ
  have hτ_eq_abs :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) (endAbs - seed) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seed + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
    have htarget_gap : endAbs - seed = gap := by
      linarith [hendpoint]
    simpa [htarget_gap] using hτ_eq
  have hτ_not_lt_initial :
      ¬ f (A k + (seed + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- The original bad endpoint blocks the shifted `sSup` endpoint from already having strict slack.
    exact shiftedGoodPrefixEndpoint_not_lt_initial
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hseed hseed_mem (le_rfl : αbar ≤ αbar) htarget_abs hτ_abs hτ_eq_abs hleftτ <| by
        simpa [hendpoint] using hendpoint_bad
  have hτ_open : τ ∈ Set.Ioo (0 : ℝ) δloc := by
    -- The first-bad-time endpoint still lies inside the local quarter-gap window.
    refine ⟨hτ.1, ?_⟩
    linarith [hτ.2, hgap.2, hδloc_pos]
  have hseed_zero : seed + (0 : ℝ) ∈ Set.Icc (0 : ℝ) αbar := by
    simpa using hseed
  have hseed_zero_mem :
      A k + (seed + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    simpa using hseed_mem
  have hseed_zero_lt_initial :
      f (A k + (seed + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    simpa using hseed_lt_initial
  have hτ_nonmem :
      A k + (seed + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
    -- Endpoint membership would force strict endpoint slack, contradicting the `sSup` obstruction.
    have hτ_nonmem_zero :
        A k + ((seed + (0 : ℝ)) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
      exact midpointEndpointNonmemOfNonStrictSlack
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hseed_zero hseed_zero_mem hseed_zero_lt_initial hτ_open
        (by
          intro q hq hq_lt
          simpa [add_assoc] using hleftτ q hq hq_lt)
        (by simpa [add_assoc] using hτ_not_lt_initial)
    simpa [add_assoc] using hτ_nonmem_zero
  refine ⟨τ, hτ, hτ_eq, hleftτ, hτ_not_lt_initial, ?_⟩
  -- Package the shifted `sSup` endpoint as the earlier fixed-endpoint bad-seed object.
  simpa [add_assoc] using
    midpointTauBadSeedPackage
      (A := A) (k := k) (seedAbs := seed) (β := 0) (τ := τ)
      (hseedβ := by simpa using hseed)
      (hseedβ_mem := by simpa using hseed_mem)
      (hβ_lt_initial := by simpa using hseed_lt_initial)
      (hτ_short := by
        refine ⟨hτ.1, ?_⟩
        linarith [hτ.2, hgap.2])
      (hleft := by
        intro q hq hq_lt
        simpa [add_assoc] using hleftτ q hq hq_lt)
      (hseedβ_local := by
        rcases hseed_local with ⟨η, hη_pos, hη_mem⟩
        refine ⟨η, hη_pos, ?_⟩
        intro q hq
        have hq_gap : q ∈ Set.Ioc (0 : ℝ) (min gap η) := by
          refine ⟨hq.1, le_min ?_ ?_⟩
          · exact le_trans (le_trans hq.2 (min_le_left _ _)) hτ.2
          · exact le_trans hq.2 (min_le_right _ _)
        simpa [add_assoc] using hη_mem q hq_gap)
      (by simpa [add_assoc] using hτ_nonmem)






/-- Helper for Chapter02 Theorem 2.5.4: a strict-good suffix base together with one local
right-neighborhood witness already determines the first-bad-time package on that suffix. This
owner stays upstream because it depends only on `SeededBadTimeCore` APIs. -/
lemma strictGoodSuffixFirstBadPackageCore
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs gap δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hseed_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hgap_bad :
      A k + (seedAbs + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) gap,
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hgap
      hseed_local hgap_bad
  have hτ_open : τ ∈ Set.Ioo (0 : ℝ) δloc := by
    -- The first bad suffix endpoint remains inside the ambient short-radius window.
    refine ⟨hτ.1, ?_⟩
    linarith [hτ.2, hgap.2, hδloc_pos]
  have hseed_zero : seedAbs + (0 : ℝ) ∈ Set.Icc (0 : ℝ) αbar := by
    -- Rewriting the seed at local time `0` matches the original strict-good suffix base.
    simpa using hseedAbs
  have hseed_zero_mem :
      A k + (seedAbs + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- The same rewrite identifies the packaged base membership.
    simpa using hseed_mem
  have hseed_zero_lt_initial :
      f (A k + (seedAbs + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- The packaged base strict slack is unchanged at local time `0`.
    simpa using hseed_lt_initial
  have hτ_nonmem_zero :
      A k + ((seedAbs + (0 : ℝ)) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0 := by
    -- Endpoint membership would upgrade the first-bad-time obstruction to strict endpoint slack.
    exact midpointEndpointNonmemOfNonStrictSlack
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseed_zero hseed_zero_mem hseed_zero_lt_initial hτ_open
      (by
        intro q hq hq_lt
        simpa [add_assoc] using hleft q hq hq_lt)
      (by simpa [add_assoc] using hτ_not_lt_initial)
  have hτ_nonmem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
    -- Collapse the redundant zero-shift packaging back to the original suffix endpoint.
    simpa [add_assoc] using hτ_nonmem_zero
  refine ⟨τ, hτ, hτ_eq, hleft, hτ_not_lt_initial, ?_⟩
  -- Package the first bad suffix endpoint as the canonical fixed-endpoint bad package.
  simpa [add_assoc] using
    midpointTauBadSeedPackage
      (A := A) (k := k) (seedAbs := seedAbs) (β := 0) (τ := τ)
      (hseedβ := hseed_zero) (hseedβ_mem := hseed_zero_mem)
      (hβ_lt_initial := hseed_zero_lt_initial)
      (hτ_short := by
        refine ⟨hτ.1, ?_⟩
        linarith [hτ.2, hgap.2])
      (hleft := by
        intro q hq hq_lt
        simpa [add_assoc] using hleft q hq hq_lt)
      (hseedβ_local := by
        rcases hseed_local with ⟨η, hη_pos, hη_mem⟩
        refine ⟨η, hη_pos, ?_⟩
        intro q hq
        have hq_gap : q ∈ Set.Ioc (0 : ℝ) (min gap η) := by
          refine ⟨hq.1, le_min ?_ ?_⟩
          · exact le_trans (le_trans hq.2 (min_le_left _ _)) hτ.2
          · exact le_trans hq.2 (min_le_right _ _)
        -- Restrict the original suffix neighborhood down to the shorter first-bad-time cap.
        simpa [add_assoc] using hη_mem q hq_gap)
      hτ_nonmem_zero

/-- Helper for Chapter02 Theorem 2.5.4: package the first-bad suffix endpoint together with the
midpoint witness data returned by `seededPrefixFirstBadTimeData`. This keeps the first-bad-time
geometry and the canonical `badSeedPackage` in one early owner. -/
lemma strictGoodSuffixFirstBadDataCore
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs gap δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hseed_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hgap_bad :
      A k + (seedAbs + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ τ βmid,
      τ ∈ Set.Ioc (0 : ℝ) gap ∧
      τ = sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) gap ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ρ,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      (∃ ηmid > 0, ∀ t ∈ Set.Ioc βmid (min gap (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hgap
      hseed_local hgap_bad
  have hτ_open : τ ∈ Set.Ioo (0 : ℝ) δloc := by
    -- The first bad suffix endpoint remains inside the ambient short-radius window.
    refine ⟨hτ.1, ?_⟩
    linarith [hτ.2, hgap.2, hδloc_pos]
  have hseed_zero : seedAbs + (0 : ℝ) ∈ Set.Icc (0 : ℝ) αbar := by
    -- Rewriting the seed at local time `0` matches the original strict-good suffix base.
    simpa using hseedAbs
  have hseed_zero_mem :
      A k + (seedAbs + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- The same rewrite identifies the packaged base membership.
    simpa using hseed_mem
  have hseed_zero_lt_initial :
      f (A k + (seedAbs + (0 : ℝ)) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- The packaged base strict slack is unchanged at local time `0`.
    simpa using hseed_lt_initial
  have hτ_nonmem_zero :
      A k + ((seedAbs + (0 : ℝ)) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉
        initialSublevelSet f A.x0 := by
    -- Endpoint membership would upgrade the first-bad-time obstruction to strict endpoint slack.
    exact midpointEndpointNonmemOfNonStrictSlack
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseed_zero hseed_zero_mem hseed_zero_lt_initial hτ_open
      (by
        intro q hq hq_lt
        simpa [add_assoc] using hleft q hq hq_lt)
      (by simpa [add_assoc] using hτ_not_lt_initial)
  have hpkgτ :
      badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
    -- Package the first bad suffix endpoint once so later owners can consume one canonical
    -- `badSeedPackage` instead of rebuilding it from the midpoint data.
    simpa [add_assoc] using
      midpointTauBadSeedPackage
        (A := A) (k := k) (seedAbs := seedAbs) (β := 0) (τ := τ)
        (hseedβ := hseed_zero) (hseedβ_mem := hseed_zero_mem)
        (hβ_lt_initial := hseed_zero_lt_initial)
        (hτ_short := by
          refine ⟨hτ.1, ?_⟩
          linarith [hτ.2, hgap.2])
        (hleft := by
          intro q hq hq_lt
          simpa [add_assoc] using hleft q hq hq_lt)
        (hseedβ_local := by
          rcases hseed_local with ⟨η, hη_pos, hη_mem⟩
          refine ⟨η, hη_pos, ?_⟩
          intro q hq
          have hq_gap : q ∈ Set.Ioc (0 : ℝ) (min gap η) := by
            refine ⟨hq.1, le_min ?_ ?_⟩
            · exact le_trans (le_trans hq.2 (min_le_left _ _)) hτ.2
            · exact le_trans hq.2 (min_le_right _ _)
          -- Restrict the original suffix neighborhood down to the shorter first-bad-time cap.
          simpa [add_assoc] using hη_mem q hq_gap)
        hτ_nonmem_zero
  -- Keep the midpoint witness data and the packaged endpoint obstruction in one upstream owner.
  exact ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
    hβmid_lt_initial, ⟨ηmid, hηmid_pos, hηmid_extend⟩, hpkgτ⟩






/-- Helper for Chapter02 Theorem 2.5.4: if the inner first-bad-time extracted from a fixed-endpoint
bad package lands strictly before the outer first-bad suffix endpoint, then the outer verified
prefix already forces strict slack there and yields an immediate contradiction. -/
lemma nestedBadPackageStrictBranchFalse
    (A : InexactLineSearchMethod f g)
    (μ αbar ε δloc : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    {seedAbs τ σ : ℝ}
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) τ)
    (hσ_not_lt_initial :
      ¬ f (A k + (seedAbs + σ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0) :
    False := by
  have hσ_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) σ,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro q hq
    -- Every point before the inner first-bad time still lies on the original verified prefix.
    exact hleft q ⟨hq.1, hq.2.trans hσ.2.le⟩ (lt_of_le_of_lt hq.2 hσ.2)
  have hσ_lt_delta : σ < δloc := by
    -- The outer first-bad suffix endpoint is already inside the half-radius cap.
    have hδloc_pos : 0 < δloc := by
      linarith [hτ_short.1, hτ_short.2]
    have hσ_lt_half : σ < δloc / 2 := lt_of_lt_of_le hσ.2 hτ_short.2
    linarith
  have hσ_lt_initial :
      f (A k + (seedAbs + σ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
    -- The strict-good base value transports strict slack across the whole inner verified prefix.
    exact shiftedGoodPrefixEndpoint_strictSlack_lt_initial
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial ⟨hσ.1, hσ_lt_delta⟩ hσ_prefix
  exact hσ_not_lt_initial hσ_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: the unresolved fixed-endpoint equality branch should be
handled directly on the original absolute ray, without re-entering the later midpoint owner
cycle. -/
lemma firstBadTimeMidpointData
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ_eq :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    ∃ βmid ηmid,
      βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      0 < ηmid ∧
      (∀ t ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  rcases hpkgτ with ⟨_, _, _, _, _, _, hseed_local, hendpoint_bad⟩
  obtain ⟨τ', βmid, hτ', hτ'_eq, _, _, hβmid, hβmid_prefix, hβmid_lt_initial,
      ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem hseed_lt_initial
      hτ_short hseed_local hendpoint_bad
  have hτ'_eq_tau : τ' = τ := by
    rw [hτ'_eq, ← hτ_eq]
  -- Route correction: normalize the first-bad-time package back to the original endpoint `τ`
  -- before extracting the midpoint data needed for the remaining endpoint-membership owner.
  subst hτ'_eq_tau
  exact ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩

/-- Helper for Chapter02 Theorem 2.5.4: the midpoint extracted from the original-ray first-bad
time data packages the reseeded strict-good seed and the fixed target `seedAbs + τ` into the
local-coordinate setup expected by any earlier endpoint bridge. -/
lemma firstBadTimeMidpointTargetData
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ δloc βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ t ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    (seedAbs + βmid) ∈ Set.Icc (0 : ℝ) αbar ∧
      A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      τ - βmid ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) (δloc / 2)) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + ((seedAbs + βmid) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  have hβmid_open : βmid ∈ Set.Ioo (0 : ℝ) τ := by
    constructor
    · -- The midpoint lies strictly to the right of `τ / 2`, so it is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_half_lt_βmid, hβmid.2]
    · exact hβmid.2
  have hτ_target : τ ∈ Set.Ioc βmid (min τ (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min le_rfl ?_⟩
    -- The midpoint sits to the right of `τ - δloc / 2`, so the fixed target `τ` lies in the admissible local cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  -- Repackage the midpoint data at the natural `shiftedStrictGoodSeedTargetData` abstraction layer.
  exact shiftedStrictGoodSeedTargetData
    (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := τ) (β := βmid)
    (t := τ) (δloc := δloc) hseedAbs hτ_endpoint_le_alpha hβmid_open hβmid_prefix
    (by
      refine ⟨ηmid, hηmid_pos, ?_⟩
      intro q hq
      exact hηmid_extend q hq)
    hτ_target

/-- Helper for Chapter02 Theorem 2.5.4: the first-bad-time midpoint data repackage to one
reseeded strict-good local-cap datum at the midpoint seed `seedAbs + βmid`. -/
private lemma midpointSeedReseededCoreData
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    let seedMid' : ℝ := seedAbs + βmid
    seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
      A k + seedMid' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      τ - βmid ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) (δloc / 2)) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  have hβmid_open : βmid ∈ Set.Ioo (0 : ℝ) τ := by
    constructor
    · -- The midpoint lies strictly to the right of `τ / 2`, hence it is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_half_lt_βmid, hβmid.2]
    · exact hβmid.2
  have hτ_target : τ ∈ Set.Ioc βmid (min τ (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min le_rfl ?_⟩
    -- The midpoint lies to the right of `τ - δloc / 2`, so `τ` stays inside the local half cap.
    have hτ_minus_lt_beta : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    linarith
  -- Repackage the midpoint data directly at the stable `shiftedStrictGoodSeedTargetData` surface.
  exact shiftedStrictGoodSeedTargetData
    (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := τ) (β := βmid)
    (t := τ) (δloc := δloc) hseedAbs hτ_endpoint_le_alpha hβmid_open hβmid_prefix
    (by
      refine ⟨ηmid, hηmid_pos, ?_⟩
      intro q hq
      exact hηmid_extend q hq)
    hτ_target

/-- Helper for Chapter02 Theorem 2.5.4: the original strict-left prefix transports to the
reseeded local ray rooted at `seedMid' = seedAbs + βmid`. -/
private lemma midpointReseededResidualPrefixCore
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seedAbs seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid) :
    ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
      A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro q hq hq_lt
  have hq_shift_lt : βmid + q < τ := by
    -- The reseeded local strict-left point still lies strictly before the original endpoint.
    linarith
  have hq_shift :
      βmid + q ∈ Set.Icc (0 : ℝ) τ := by
    refine ⟨add_nonneg hβmid_nonneg hq.1, hq_shift_lt.le⟩
  have htransport :
      A k + (seedAbs + (βmid + q)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Reuse the original strict-left prefix at the shifted coordinate.
    exact hleft (βmid + q) hq_shift hq_shift_lt
  have hrewrite : seedMid' + q = seedAbs + (βmid + q) := by
    rw [hseedMid'_eq]
    ring
  -- Normalize the reseeded coordinate back to the original absolute coordinate.
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using htransport

/-- Helper for Chapter02 Theorem 2.5.4: once the midpoint data are reseeded at `seedMid'`, the
local strict-good data package to one fixed-endpoint bad package at the same absolute endpoint. -/
private lemma midpointReseededBadPackageCore
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hseedMid' : seedMid' ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid'_mem :
      A k + seedMid' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_lt_initial :
      f (A k + seedMid' • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hpost_seed :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid)
    (hendpoint_bad :
      A k + (seedMid' + (τ - βmid)) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid) := by
  have hresidual_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Transport the original strict-left prefix to the reseeded local coordinates.
    exact midpointReseededResidualPrefixCore
      (A := A) (k := k) hseedMid'_eq hleft hβmid_nonneg
  -- Package the reseeded strict-good data at the same absolute endpoint.
  exact secondEqCapEndpointPackage
    (A := A) (k := k) hseedMid' hseedMid'_mem hseedMid'_lt_initial hshort_gap
    hresidual_prefix hpost_seed hendpoint_bad

/-- Helper for Chapter02 Theorem 2.5.4: the reseeded bad package stores nonmembership of the
absolute endpoint `seedAbs + τ`. -/
private lemma midpointReseededEndpointNonmemCore
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid)) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  rcases hpkg_reseeded with ⟨_, _, _, _, _, _, _, hendpoint_nonmem⟩
  have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
    -- The reseeded local endpoint is the same absolute endpoint.
    rw [hseedMid'_eq]
    ring
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_nonmem

/-- Helper for Chapter02 Theorem 2.5.4: endpoint nonmembership rules out strict objective slack
at that same endpoint. -/
private lemma outerEndpointNotLtInitialOfEndpointNonmem
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seedAbs τ : ℝ}
    (hendpoint_nonmem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 := by
  intro hlt
  -- Convert the strict inequality into sublevel-set membership and contradict the stored
  -- endpoint nonmembership.
  exact hendpoint_nonmem <| mem_initialSublevelSet.mpr hlt.le

/-- Helper for Chapter02 Theorem 2.5.4: the original outer ray data packages directly as a fixed
bad endpoint once endpoint nonmembership is known. -/
private lemma outerBadSeedPackageOfEndpointNonmem
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedAbs τ : ℝ}
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint_nonmem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
  refine ⟨hseedAbs, hτ_short, ?_, hseed_mem, hseed_lt_initial, hleft, ?_, hendpoint_nonmem⟩
  · -- The packaged endpoint is exactly the original outer endpoint.
    ring
  · refine ⟨τ / 2, by linarith [hτ_short.1], ?_⟩
    intro q hq
    -- Restrict the original verified prefix to the smaller local neighborhood `q ≤ τ / 2 < τ`.
    have hq_lt_tau : q < τ := by
      have hq_le_half : q ≤ τ / 2 := le_trans hq.2 (min_le_right _ _)
      linarith [hτ_short.1]
    exact hleft q ⟨hq.1.le, hq_lt_tau.le⟩ hq_lt_tau

/-- Helper for Chapter02 Theorem 2.5.4: a reseeded fixed-endpoint bad package at the original
first-bad-time midpoint data is impossible. -/
lemma midpointReseededBadPackageImpossible
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs seedMid' τ βmid δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    {ηmid : ℝ}
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_eq : seedMid' = seedAbs + βmid)
    (hseedMid'_cap_le_alpha : seedMid' + (τ - βmid) ≤ αbar)
    (hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid)) :
    False := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  obtain ⟨τ₂, hτ₂, hτ₂_eq, hleft₂, hτ₂_not_lt_initial, _⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedMid'_cap_le_alpha hpkg_reseeded
  rcases eq_or_lt_of_le hτ₂.2 with hτ₂_eq_cap | hτ₂_lt_cap
  · have hendpoint_nonmem :
        A k + (seedAbs + τ) • u ∉ initialSublevelSet f A.x0 := by
      -- Rewrite the stored bad-endpoint nonmembership back to the original absolute endpoint.
      exact midpointReseededEndpointNonmemCore
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedAbs := seedAbs)
        (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hpkg_reseeded
    have hτ_not_lt_initial :
        ¬ f (A k + (seedAbs + τ) • u) < f A.x0 := by
      -- Endpoint nonmembership already rules out strict slack at that same absolute endpoint.
      simpa [u] using
        outerEndpointNotLtInitialOfEndpointNonmem
          (A := A) (k := k) (seedAbs := seedAbs) (τ := τ) hendpoint_nonmem
    have hpkg_outer :
        badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ := by
      -- Repackage the original outer endpoint so the remaining contradiction stays on the
      -- original absolute ray.
      exact outerBadSeedPackageOfEndpointNonmem
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) hseedAbs hseed_mem
        hseed_lt_initial hτ_short hleft hendpoint_nonmem
    have houterImpossible : False := by
      obtain ⟨σ, hσ, hσ_eq, _, hσ_not_lt_initial, _⟩ :=
        fixedEndpointSupFirstBadPackage
          A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
          hαbar_spec hkε hδloc_pos hδloc_spec hτ_endpoint_le_alpha hpkg_outer
      rcases eq_or_lt_of_le hσ.2 with hσ_eq_branch | hσ_lt
      · have hτ_eq :
            τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
              ∀ t ∈ Set.Icc (0 : ℝ) β,
                A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
          -- Route correction: recover the original outer first-bad-time `sSup` identity and
          -- reuse the earlier endpoint-membership owner instead of re-entering the reseeded
          -- normalization loop.
          simpa [hσ_eq_branch] using hσ_eq
        have hendpoint_mem :
            A k + (seedAbs + τ) • u ∈ initialSublevelSet f A.x0 := by
          -- The original-ray fixed-endpoint package now fits the local first-bad-time endpoint
          -- bridge directly.
          exact _root_.firstBadTimeEndpointMemCore
            A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
            hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
            hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkg_outer
        exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkg_outer) hendpoint_mem
      · -- The strict inner branch already contradicts the verified original strict-good prefix.
        exact _root_.nestedBadPackageStrictBranchFalse
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial hτ_short hleft
          ⟨hσ.1, hσ_lt⟩ hσ_not_lt_initial
    exact houterImpossible
  · have hinner_le_outer : βmid + τ₂ ≤ τ := by
      -- The reseeded inner obstruction still lies before the original bad endpoint.
      linarith [hτ₂.2]
    have hinner_lt_outer : βmid + τ₂ < τ := by
      -- The strict branch lands strictly inside the already verified original prefix.
      linarith [hτ₂_lt_cap, hβmid.2]
    have hβmid_pos : 0 < βmid := by
      -- The midpoint lies strictly to the right of `τ / 2`, hence in particular it is positive.
      have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ_short.1]
    have hβmid_nonneg : 0 ≤ βmid := hβmid_pos.le
    have hinner_mem :
        A k + (seedAbs + (βmid + τ₂)) • u ∈ initialSublevelSet f A.x0 := by
      -- Transport the inner obstruction back to the original strict-left prefix.
      exact hleft (βmid + τ₂) ⟨add_nonneg hβmid_nonneg hτ₂.1.le, hinner_lt_outer.le⟩
        hinner_lt_outer
    have hinner_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) (βmid + τ₂),
          A k + (seedAbs + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
      · -- The endpoint case is exactly the transported inner obstruction.
        simpa [u, hq_eq, add_assoc, add_left_comm, add_comm] using hinner_mem
      · -- Every strict-left point still comes from the original verified prefix.
        have hq_lt_tau : q < τ := lt_of_lt_of_le hq_lt hinner_le_outer
        exact hleft q ⟨hq.1, hq_lt_tau.le⟩ hq_lt_tau
    have hinner_lt_delta : βmid + τ₂ < δloc := by
      -- The transported strict-branch endpoint still lies inside the original short cap.
      linarith [hinner_lt_outer, hτ_short.2, hδloc_pos]
    have hinner_lt_initial :
        f (A k + (seedAbs + (βmid + τ₂)) • u) < f A.x0 := by
      -- Strict endpoint slack propagates from the original strict-good seed along that prefix.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial
          ⟨add_pos_of_nonneg_of_pos hβmid_nonneg hτ₂.1, hinner_lt_delta⟩ hinner_prefix
    have hrewrite : seedMid' + τ₂ = seedAbs + (βmid + τ₂) := by
      -- Rewrite the reseeded coordinate back to the original absolute coordinate.
      rw [hseedMid'_eq]
      ring
    have hinner_lt_initial' :
        f (A k + (seedMid' + τ₂) • u) < f A.x0 := by
      -- State the contradiction in the reseeded coordinates expected by the inner package.
      simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hinner_lt_initial
    exact hτ₂_not_lt_initial hinner_lt_initial'

/-- Helper for Chapter02 Theorem 2.5.4: one midpoint witness together with the original
first-bad-time prefix already forces the endpoint `seedAbs + τ` back into the initial sublevel
set. -/
lemma midpointEndpointMemOfMidpointData
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  by_contra hendpoint_bad
  have hβmid_pos : 0 < βmid := by
    -- The midpoint lies strictly to the right of `τ / 2`, so in particular it is positive.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ_short.1]
  let seedMid' : ℝ := seedAbs + βmid
  have hmid_reseeded :
      seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
        A k + seedMid' • u ∈ initialSublevelSet f A.x0 ∧
        τ - βmid ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) (δloc / 2)) ∧
        (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
          A k + (seedMid' + q) • u ∈ initialSublevelSet f A.x0) := by
    -- Repackage the midpoint witness once at the reseeded fixed-target surface.
    simpa [seedMid', u] using
      midpointSeedReseededCoreData
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
        hseed_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
        hηmid_extend
  rcases hmid_reseeded with ⟨hseedMid', hseedMid'_mem, hmid_gap, hpost_seed⟩
  have hseedMid'_eq : seedMid' = seedAbs + βmid := by
    -- The concrete reseeded seed is exactly the midpoint offset on the original ray.
    dsimp [seedMid']
  have hseedMid'_cap_le_alpha : seedMid' + (τ - βmid) ≤ αbar := by
    -- Rewriting the reseeded endpoint recovers the original capped endpoint `seedAbs + τ`.
    have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
      rw [hseedMid'_eq]
      ring
    rw [hrewrite]
    exact hτ_endpoint_le_alpha
  have hseedMid'_lt_initial :
      f (A k + seedMid' • u) < f A.x0 := by
    -- The midpoint strict slack becomes the strict-good seed value for the reseeded suffix.
    simpa [u, hseedMid'_eq, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The reseeded residual gap stays inside the original short half-radius cap.
    exact ⟨hmid_gap.1, le_trans hmid_gap.2 (min_le_right _ _)⟩
  have hendpoint_reseeded_bad :
      A k + (seedMid' + (τ - βmid)) • u ∉ initialSublevelSet f A.x0 := by
    have hrewrite : seedMid' + (τ - βmid) = seedAbs + τ := by
      rw [hseedMid'_eq]
      ring
    -- Rewrite the bad endpoint back to the reseeded local coordinates.
    simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_bad
  have hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid) := by
    -- Package the midpoint-reseeded data as the canonical fixed-endpoint bad package.
    exact midpointReseededBadPackageCore
      (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedAbs := seedAbs)
      (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hseedMid'
      hseedMid'_mem hseedMid'_lt_initial hshort_gap hpost_seed hleft hβmid_pos.le
      hendpoint_reseeded_bad
  -- Route correction: reduce the endpoint-membership claim to the earlier fixed-endpoint
  -- contradiction on the reseeded midpoint package.
  exact midpointReseededBadPackageImpossible
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hseed_mem hseed_lt_initial
    hτ_endpoint_le_alpha hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial
    hηmid_pos hηmid_extend hseedMid'_eq hseedMid'_cap_le_alpha hpkg_reseeded

/-- Helper for Chapter02 Theorem 2.5.4: once the equality branch is normalized to one midpoint
package on the original ray, the remaining work is to rebuild endpoint membership at
`seedAbs + τ` without appealing to the downstream cap-owner cycle. -/
lemma firstBadTimeEndpointMemCore
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ_eq :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  obtain ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩ :=
    firstBadTimeMidpointData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem hseed_lt_initial
      hτ_short hτ_eq hpkgτ
  -- Route correction: the midpoint package is now discharged by the earlier reseeded endpoint
  -- owner, so this theorem is just its direct specialization to the first-bad-time data.
  exact midpointEndpointMemOfMidpointData
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
    hseed_lt_initial hτ_short hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
    hηmid_extend

/-- Helper for Chapter02 Theorem 2.5.4: the unresolved fixed-endpoint equality branch should be
handled directly on the original absolute ray, without re-entering the later midpoint owner
cycle. -/
lemma nestedBadPackageEqBranchFalse
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ_eq :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    False := by
  have hendpoint_mem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Route correction: reduce the equality branch to one explicit endpoint-membership owner on
    -- the original ray before taking the final bad-package contradiction.
    exact firstBadTimeEndpointMemCore
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  -- The bad package already stores the negation of this endpoint membership.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkgτ) hendpoint_mem

/-- Helper for Chapter02 Theorem 2.5.4: a fixed-endpoint bad package at the outer first-bad
suffix endpoint is impossible. The strict inner branch already contradicts the verified prefix,
so only the equality branch remains as the live blocker. -/
lemma strictGoodSuffixBadPackageImpossible
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    False := by
  obtain ⟨σ, hσ, hσ_eq, hleftσ, hσ_not_lt_initial, hpkgσ⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ_endpoint_le_alpha hpkgτ
  rcases eq_or_lt_of_le hσ.2 with hσ_eq_branch | hσ_lt
  · -- Route correction: the only remaining work is the fixed-endpoint equality branch.
    have hτ_eq :
        τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) β,
            A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
      -- Rewrite the fixed-endpoint `sSup` identity along the equality branch `σ = τ`.
      simpa [hσ_eq_branch] using hσ_eq
    exact nestedBadPackageEqBranchFalse
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  · -- The strict inner branch is already impossible by the outer strict-good prefix.
    exact nestedBadPackageStrictBranchFalse
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial hτ_short hleft
      ⟨hσ.1, hσ_lt⟩ hσ_not_lt_initial








/-- Helper for Chapter02 Theorem 2.5.4: the equality branch of the second first-bad-time package
canonicalizes to one descended bad package at the new first-bad endpoint `seedMid + τ₃`. This
separates the package descent from the final contradiction still needed in
`shiftedMidpointPackageBridgesTau`. -/
lemma secondEqCapDescendedPackage
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedMid τ₂ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_cap_le_alpha : seedMid + τ₂ ≤ αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ₂_short : τ₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft₂ :
      ∀ q ∈ Set.Icc (0 : ℝ) τ₂, q < τ₂ →
        A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hpost_seed₂ :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ₂ η),
        A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hendpoint₂_bad :
      A k + (seedMid + τ₂) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    ∃ τ₃ seed₃ gap₃,
      τ₃ ∈ Set.Ioc (0 : ℝ) τ₂ ∧
      τ₃ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ₂ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ₃, t < τ₃ →
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      ¬ f (A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      badSeedPackage (k := k) A αbar δloc (seedMid + τ₃) seed₃ gap₃ ∧
      seedMid < seed₃ ∧
      gap₃ < τ₃ := by
  have hpkg₂ :
      badSeedPackage (k := k) A αbar δloc (seedMid + τ₂) seedMid τ₂ := by
    -- First package the second equality-branch data at the fixed endpoint `seedMid + τ₂`.
    exact secondEqCapEndpointPackage
      (A := A) (k := k) hseedMid hseedMid_mem hseedMid_lt_initial hτ₂_short
      hleft₂ hpost_seed₂ hendpoint₂_bad
  obtain ⟨τ₃, hτ₃, hτ₃_eq, hleft₃, hτ₃_not_lt_initial, hpkg₃⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedMid_cap_le_alpha hpkg₂
  have hendpoint₃_le_alpha : seedMid + τ₃ ≤ αbar := by
    -- The descended first-bad endpoint still lies inside the admissible short ray.
    linarith [hτ₃.2, hseedMid_cap_le_alpha]
  obtain ⟨seed₃, gap₃, hpkg₄, hseedMid_lt_seed₃, hgap₃_lt_τ₃, _⟩ :=
    fixedEndpointAdvanceBadSeed
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hendpoint₃_le_alpha hpkg₃
  -- Keep the descended package together with the original `sSup` data so the remaining blocker
  -- is only the final endpoint-membership contradiction.
  exact ⟨τ₃, seed₃, gap₃, hτ₃, hτ₃_eq, hleft₃, hτ₃_not_lt_initial, hpkg₄,
    hseedMid_lt_seed₃, hgap₃_lt_τ₃⟩

/-- Helper for Chapter02 Theorem 2.5.4: package the descended equality-branch data in the
shifted coordinate `β₃ = seed₃ - seedMid`, so the remaining blocker is only the final fixed-target
endpoint argument. -/
lemma secondEqCapShiftedSeedData
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seedMid τ₃ seed₃ gap₃ : ℝ}
    (hpkg₄ : badSeedPackage (k := k) A αbar δloc (seedMid + τ₃) seed₃ gap₃)
    (hseedMid_lt_seed₃ : seedMid < seed₃)
    (hgap₃_lt_τ₃ : gap₃ < τ₃) :
    let β₃ : ℝ := seed₃ - seedMid
    β₃ ∈ Set.Ioo (0 : ℝ) τ₃ ∧
      seedMid + β₃ = seed₃ ∧
      τ₃ = β₃ + gap₃ ∧
      seed₃ ∈ Set.Icc (0 : ℝ) αbar ∧
      A k + (seedMid + β₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + (seedMid + β₃) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      (∃ η > 0, ∀ t ∈ Set.Ioc β₃ (min τ₃ (β₃ + η)),
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      τ₃ ∈ Set.Ioc β₃ (min τ₃ (β₃ + δloc / 2)) := by
  rcases hpkg₄ with ⟨hseed₃, hgap₃, hendpoint₃, hseed₃_mem, hseed₃_lt_initial, _, hseed₃_local,
    _⟩
  dsimp
  have hβ₃_open : seed₃ - seedMid ∈ Set.Ioo (0 : ℝ) τ₃ := by
    constructor
    · -- The descended seed really lies strictly to the right of the midpoint seed.
      linarith
    · -- The residual gap identity places the shifted seed strictly before the descended target.
      linarith [hendpoint₃, hgap₃.1]
  have hτ₃_eq_shift : τ₃ = (seed₃ - seedMid) + gap₃ := by
    linarith [hendpoint₃]
  refine ⟨hβ₃_open, ?_, hτ₃_eq_shift, hseed₃, ?_, ?_, ?_, ?_⟩
  · -- Rewrite the shifted coordinate back to the descended seed.
    ring
  · -- The descended seed membership is unchanged after the arithmetic rewrite.
    have hrewrite : seedMid + (seed₃ - seedMid) = seed₃ := by ring
    simpa [hrewrite] using hseed₃_mem
  · -- The descended seed already carries its own strict slack in the bad package.
    have hrewrite : seedMid + (seed₃ - seedMid) = seed₃ := by ring
    simpa [hrewrite] using hseed₃_lt_initial
  · rcases hseed₃_local with ⟨η, hη_pos, hη_mem⟩
    refine ⟨η, hη_pos, ?_⟩
    intro t ht
    have ht_local : t - (seed₃ - seedMid) ∈ Set.Ioc (0 : ℝ) (min gap₃ η) := by
      refine ⟨?_, le_min ?_ ?_⟩
      · linarith [ht.1]
      · have ht_le_τ₃ : t ≤ τ₃ := le_trans ht.2 (min_le_left _ _)
        linarith [hτ₃_eq_shift]
      · have ht_le_shift : t ≤ (seed₃ - seedMid) + η := le_trans ht.2 (min_le_right _ _)
        linarith
    have hrewrite : seed₃ + (t - (seed₃ - seedMid)) = seedMid + t := by
      ring
    -- Transport the descended package's local neighborhood back to the original midpoint
    -- coordinates.
    simpa [hrewrite, add_assoc, add_left_comm, add_comm] using
      hη_mem (t - (seed₃ - seedMid)) ht_local
  · -- The descended target sits inside the half-radius cap anchored at the shifted seed `β₃`.
    refine ⟨hβ₃_open.2, le_min le_rfl ?_⟩
    rw [hτ₃_eq_shift]
    linarith [hgap₃.2]

/-- Helper for Chapter02 Theorem 2.5.4: a midpoint package on the shifted ray rooted at `γ`
repackages to one reseeded local-cap setup at the midpoint seed `((γ + β) + βmid)`. This is the
dependency-closed part of the second midpoint descent that does not require the later endpoint
contradiction owner. -/
lemma midpointSeedReseededData
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ δloc s β t τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hs_le_alpha : s ≤ αbar)
    (hγβ : γ + β ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (ht : t ∈ Set.Ioc β (min (s - γ) (β + δloc / 2)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (t - β))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + ((γ + β) + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min (t - β) (βmid + ηmid)),
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    let seedMid : ℝ := (γ + β) + βmid
    seedMid ∈ Set.Icc (0 : ℝ) αbar ∧
      seedMid + (τ - βmid) ≤ αbar ∧
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 ∧
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
      (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let seedMid : ℝ := (γ + β) + βmid
  have hτ_le_cap : τ ≤ t - β := hτ.2
  have hβmid_pos : 0 < βmid := by
    -- The midpoint lies strictly to the right of `τ / 2`.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The residual midpoint gap stays inside the strict half-radius cap.
    exact ⟨(midpointResidualGap_mem_shortCap hβmid).1, (midpointResidualGap_mem_shortCap hβmid).2.le⟩
  have hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar := by
    constructor
    · -- The reseeded midpoint parameter remains nonnegative.
      dsimp [seedMid]
      exact add_nonneg hγβ.1 hβmid_pos.le
    · -- The midpoint lies before the concrete target `t`, which itself lies before `s`.
      dsimp [seedMid]
      have hseed_lt_t : γ + β + βmid < γ + t := by
        linarith [hβmid.2, hτ.2]
      have hγt_le_s : γ + t ≤ s := by
        have ht_le_gap : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
        linarith
      exact le_trans hseed_lt_t.le (le_trans hγt_le_s hs_le_alpha)
  have hseedMid_mem :
      A k + seedMid • u ∈ initialSublevelSet f A.x0 := by
    -- The midpoint prefix already certifies the reseeded base point itself.
    simpa [seedMid, u, add_assoc, add_left_comm, add_comm] using
      hβmid_prefix βmid ⟨hβmid_pos.le, le_rfl⟩
  have hseedMid_lt_initial :
      f (A k + seedMid • u) < f A.x0 := by
    -- The midpoint strict slack becomes the reseeded base strict slack.
    simpa [seedMid, u, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hseedMid_cap_le_alpha : seedMid + (τ - βmid) ≤ αbar := by
    -- The reseeded cap lands back at the same outer endpoint `γ + β + τ`.
    dsimp [seedMid]
    have hseedCap_le_t : γ + β + τ ≤ γ + t := by
      linarith
    have hγt_le_s : γ + t ≤ s := by
      have ht_le_gap : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
      linarith
    have hrewrite : ((γ + β) + βmid) + (τ - βmid) = γ + β + τ := by
      ring
    rw [hrewrite]
    exact le_trans hseedCap_le_t (le_trans hγt_le_s hs_le_alpha)
  have hpost_seed :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid + q) • u ∈ initialSublevelSet f A.x0 := by
    refine ⟨ηmid, hηmid_pos, ?_⟩
    intro q hq
    -- Translate the midpoint neighborhood to the local coordinate anchored at `seedMid`.
    exact postMidpointNeighborhoodToLocalSeed
      (A := A) (k := k) (γ := γ) (β := β) (τ := τ) (βmid := βmid)
      (cap := t - β) (ηmid := ηmid) hτ_le_cap hηmid_extend q hq
  exact ⟨hseedMid, hseedMid_cap_le_alpha, hseedMid_mem, hseedMid_lt_initial, hshort_gap,
    hpost_seed⟩

lemma midpointReseededResidualPrefix
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed₃ seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid) :
    ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
      A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro q hq hq_lt
  have hq_shift_lt : βmid + q < τ := by
    -- The residual strict-left point stays strictly before the original first-bad time.
    linarith
  have hq_shift :
      βmid + q ∈ Set.Icc (0 : ℝ) τ := by
    refine ⟨add_nonneg hβmid_nonneg hq.1, hq_shift_lt.le⟩
  have htransport :
      A k + (seed₃ + (βmid + q)) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Reuse the original strict-left prefix at the shifted coordinate `βmid + q`.
    exact hleft (βmid + q) hq_shift hq_shift_lt
  have hrewrite : seedMid' + q = seed₃ + (βmid + q) := by
    rw [hseedMid'_eq]
    ring
  -- Rewrite the reseeded local coordinate back to the original prefix coordinate.
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using htransport

/-- Helper for Chapter02 Theorem 2.5.4: once the midpoint-reseeded local data are rewritten in
the absolute coordinate `seedMid' = seed₃ + βmid`, they assemble the canonical fixed-endpoint bad
package at the same bad endpoint. -/
lemma midpointReseededBadPackage
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seed₃ seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
    (hseedMid' : seedMid' ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid'_mem :
      A k + seedMid' • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_lt_initial :
      f (A k + seedMid' • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hpost_seed :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid)
    (hendpoint_bad :
      A k + (seedMid' + (τ - βmid)) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0) :
    badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid) := by
  have hresidual_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Transport the original strict-left prefix to the reseeded local ray.
    exact midpointReseededResidualPrefix
      (A := A) (k := k) hseedMid'_eq hleft hβmid_nonneg
  -- Repackage the reseeded local data as the canonical fixed-endpoint bad package.
  exact secondEqCapEndpointPackage
    (A := A) (k := k) hseedMid' hseedMid'_mem hseedMid'_lt_initial hshort_gap
    hresidual_prefix hpost_seed hendpoint_bad

/-- Helper for Chapter02 Theorem 2.5.4: the reseeded bad package stores nonmembership of the
original absolute endpoint `seed₃ + τ` after rewriting `seedMid' = seed₃ + βmid`. -/
lemma midpointReseededEndpointNonmem
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {αbar δloc seed₃ seedMid' τ βmid : ℝ}
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
    (hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid)) :
    A k + (seed₃ + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∉ initialSublevelSet f A.x0 := by
  rcases hpkg_reseeded with ⟨_, _, _, _, _, _, _, hendpoint_nonmem⟩
  have hrewrite : seedMid' + (τ - βmid) = seed₃ + τ := by
    -- Rewrite the reseeded local endpoint back to the original absolute endpoint.
    rw [hseedMid'_eq]
    ring
  -- The bad package stores endpoint nonmembership exactly at that rewritten absolute endpoint.
  simpa [hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_nonmem

/-- Helper for Chapter02 Theorem 2.5.4: in the equality branch of the reseeded first-bad-time
package, the local strict-left prefix transports and stitches back into one full original
strict-left prefix on `[0, τ)`. -/
lemma midpointReseededEqCapFullPrefix
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed₃ seedMid' τ βmid τ₂ : ℝ}
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
    (hτ₂_eq_cap : τ₂ = τ - βmid)
    (hleft₂ :
      ∀ q ∈ Set.Icc (0 : ℝ) τ₂, q < τ₂ →
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
      A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hresidual_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) (τ - βmid), q < τ - βmid →
        A k + (seedMid' + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro q hq hq_lt
    have hq' : q ∈ Set.Icc (0 : ℝ) τ₂ := by
      -- The equality branch rewrites the reseeded cap back to `τ - βmid`.
      simpa [hτ₂_eq_cap] using hq
    have hq_lt' : q < τ₂ := by
      -- The strict-left side of the reseeded package is unchanged by that rewrite.
      simpa [hτ₂_eq_cap] using hq_lt
    exact hleft₂ q hq' hq_lt'
  have hright_prefix :
      ∀ q ∈ Set.Icc βmid τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    intro q hq hq_lt
    have hlocal :
        q - βmid ∈ Set.Icc (0 : ℝ) (τ - βmid) := by
      constructor
      · -- The transported coordinate starts at the reseeded origin `q = βmid`.
        exact sub_nonneg.mpr hq.1
      · -- Staying below `τ` keeps the transported coordinate inside the residual cap.
        linarith
    have hlocal_lt : q - βmid < τ - βmid := by
      -- Strictly-left absolute points remain strictly-left after subtracting the midpoint shift.
      linarith
    have htransport := hresidual_prefix (q - βmid) hlocal hlocal_lt
    have hrewrite : seedMid' + (q - βmid) = seed₃ + q := by
      -- Rewrite the reseeded local coordinate back to the absolute ray.
      rw [hseedMid'_eq]
      ring
    simpa [hrewrite, add_assoc, add_left_comm, add_comm] using htransport
  intro q hq hq_lt
  by_cases hq_le_mid : q ≤ βmid
  · -- The left piece is exactly the original midpoint prefix.
    exact hβmid_prefix q ⟨hq.1, hq_le_mid⟩
  · have hmid_le_q : βmid ≤ q := le_of_lt (lt_of_not_ge hq_le_mid)
    -- The right piece comes from the transported reseeded prefix.
    exact hright_prefix q ⟨hmid_le_q, hq.2⟩ hq_lt

/-- Helper for Chapter02 Theorem 2.5.4: once the original seed `seed₃` has one strict-good
midpoint `βmid` together with its verified left prefix and a short right extension, the fixed
endpoint `seed₃ + τ` should already lie in the initial sublevel set. -/
lemma midpointSuffixLocalSeed
    (A : InexactLineSearchMethod f g)
    {k : ℕ}
    {seed₃ τ βmid ηmid : ℝ}
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
      A k + ((seed₃ + βmid) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  refine ⟨ηmid, hηmid_pos, ?_⟩
  intro q hq
  have hq_abs : βmid + q ∈ Set.Ioc βmid (min τ (βmid + ηmid)) := by
    refine ⟨by linarith [hq.1], le_min ?_ ?_⟩
    · have hq_le_gap : q ≤ τ - βmid := le_trans hq.2 (min_le_left _ _)
      linarith
    · have hq_le_eta : q ≤ ηmid := le_trans hq.2 (min_le_right _ _)
      linarith
  -- Rewrite the suffix coordinate back to the original midpoint parameter `βmid + q`.
  simpa [add_assoc, add_left_comm, add_comm] using hηmid_extend (βmid + q) hq_abs

/-- Helper for Chapter02 Theorem 2.5.4: the fixed-endpoint equality branch should rebuild
endpoint membership on the original outer ray and then contradict the stored bad package. -/
lemma firstBadTimeMidpointDataLocal
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ_eq :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    ∃ βmid ηmid,
      βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) ∧
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0 ∧
      0 < ηmid ∧
      (∀ t ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) := by
  rcases hpkgτ with ⟨_, _, _, _, _, _, hseed_local, hendpoint_bad⟩
  obtain ⟨τ', βmid, hτ', hτ'_eq, _, _, hβmid, hβmid_prefix, hβmid_lt_initial,
      ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem hseed_lt_initial
      hτ_short hseed_local hendpoint_bad
  have hτ'_eq_tau : τ' = τ := by
    -- Normalize the recovered first-bad-time package back to the original fixed endpoint `τ`.
    rw [hτ'_eq, ← hτ_eq]
  subst hτ'_eq_tau
  -- Keep only the midpoint witness data needed for the fixed-target endpoint bridge.
  exact ⟨βmid, ηmid, hβmid, hβmid_prefix, hβmid_lt_initial, hηmid_pos, hηmid_extend⟩

/-- Helper for Chapter02 Theorem 2.5.4: the fixed-endpoint equality branch should rebuild
endpoint membership on the original outer ray and then contradict the stored bad package. -/
lemma strictGoodSuffixEqBranchFalseLocal
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs τ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hτ_eq :
      τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) β,
          A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0})
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ_not_lt_initial :
      ¬ f (A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkgτ : badSeedPackage (k := k) A αbar δloc (seedAbs + τ) seedAbs τ) :
    False := by
  have hendpoint_mem :
      A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
    -- Rebuild the outer endpoint membership from the local first-bad-time midpoint data.
    exact _root_.firstBadTimeEndpointMemCore
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  -- The bad package already records that this endpoint cannot lie in the initial sublevel set.
  exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkgτ) hendpoint_mem

/-- Helper for Chapter02 Theorem 2.5.4: a strict-good suffix base together with one local
right-neighborhood witness should already bridge its whole short residual cap. -/
lemma strictGoodSuffixCoversCap
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs gap δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hgap : gap ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hseed_local :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min gap η),
        A k + (seedAbs + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seedAbs + gap) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- Reduce the cap endpoint to the earlier first-bad-package contradiction owner.
  by_contra hgap_bad
  obtain ⟨τ, hτ, hτ_eq, hleft, hτ_not_lt_initial, hpkgτ⟩ :=
    strictGoodSuffixFirstBadPackageCore
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hgap
      hseed_local hgap_bad
  have hτ_endpoint_le_alpha : seedAbs + τ ≤ αbar := by
    -- The first-bad suffix endpoint stays inside the original admissible cap.
    linarith [hτ.2, hcap_le_alpha]
  have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The first-bad suffix endpoint inherits the same short half-radius bound as `gap`.
    exact ⟨hτ.1, le_trans hτ.2 hgap.2⟩
  obtain ⟨σ, hσ, hσ_eq, hleftσ, hσ_not_lt_initial, hpkgσ⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hτ_endpoint_le_alpha hpkgτ
  rcases eq_or_lt_of_le hσ.2 with hσ_eq_branch | hσ_lt
  · have hτ_eq :
        τ = sSup {β : ℝ | β ∈ Set.Icc (0 : ℝ) τ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) β,
            A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0} := by
      -- Rewrite the fixed-endpoint `sSup` identity along the equality branch `σ = τ`.
      simpa [hσ_eq_branch] using hσ_eq
    -- Route correction: the remaining blocker is only the fixed-endpoint equality branch on the
    -- original outer ray, so keep that endpoint reconstruction isolated in one local helper.
    exact strictGoodSuffixEqBranchFalseLocal
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedAbs hτ_endpoint_le_alpha hseed_mem
      hseed_lt_initial hτ_short hτ_eq hleft hτ_not_lt_initial hpkgτ
  · -- The strict inner branch is already impossible by the verified outer prefix.
    exact _root_.nestedBadPackageStrictBranchFalse
      A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_spec hseedAbs hseed_mem hseed_lt_initial hτ_short hleft ⟨hσ.1, hσ_lt⟩
      hσ_not_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: once the original seed `seed₃` has one strict-good
midpoint `βmid` together with its verified left prefix and a short right extension, the fixed
endpoint `seed₃ + τ` should already lie in the initial sublevel set. -/
lemma midpointEqCapEndpointMemLocal
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seed₃ τ βmid δloc ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseed₃ : seed₃ ∈ Set.Icc (0 : ℝ) αbar)
    (hseed₃_cap_le_alpha : seed₃ + τ ≤ αbar)
    (hseed₃_mem :
      A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed₃_lt_initial :
      f (A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seed₃ + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hβmid_pos : 0 < βmid := by
    -- The midpoint lies strictly to the right of `τ / 2`, hence in particular it is positive.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ_short.1]
  have hseedMid : seed₃ + βmid ∈ Set.Icc (0 : ℝ) αbar := by
    constructor
    · -- The midpoint seed stays on the nonnegative part of the search ray.
      exact add_nonneg hseed₃.1 hβmid_pos.le
    · -- The midpoint still lies to the left of the original capped endpoint `seed₃ + τ`.
      linarith [hseed₃_cap_le_alpha, hβmid.2]
  have hseedMid_cap_le_alpha : (seed₃ + βmid) + (τ - βmid) ≤ αbar := by
    -- Rewriting the shifted suffix endpoint recovers the original capped endpoint `seed₃ + τ`.
    have hrewrite : (seed₃ + βmid) + (τ - βmid) = seed₃ + τ := by ring
    rw [hrewrite]
    exact hseed₃_cap_le_alpha
  have hseedMid_mem :
      A k + (seed₃ + βmid) • u ∈ initialSublevelSet f A.x0 := by
    -- The verified midpoint prefix already contains the reseeded suffix base point itself.
    simpa [u, add_assoc, add_left_comm, add_comm] using
      hβmid_prefix βmid ⟨hβmid_pos.le, le_rfl⟩
  have hseedMid_lt_initial :
      f (A k + (seed₃ + βmid) • u) < f A.x0 := by
    -- The midpoint strict slack becomes the strict-good base value for the suffix ray.
    simpa [u, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The residual gap after the midpoint stays inside the half-radius cap.
    exact
      ⟨(midpointResidualGap_mem_shortCap hβmid).1, (midpointResidualGap_mem_shortCap hβmid).2.le⟩
  obtain ⟨η, hη_pos, hpost_seed⟩ :=
    midpointSuffixLocalSeed
      (A := A) (k := k) (seed₃ := seed₃) (τ := τ) (βmid := βmid) (ηmid := ηmid)
      hηmid_pos hηmid_extend
  have hendpoint_mem :
      A k + ((seed₃ + βmid) + (τ - βmid)) • u ∈ initialSublevelSet f A.x0 := by
    -- The remaining work is exactly the isolated suffix-cap bridge on the reseeded midpoint ray.
    simpa [u] using
      strictGoodSuffixCoversCap
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hseedMid hseedMid_cap_le_alpha hseedMid_mem
        hseedMid_lt_initial hshort_gap ⟨η, hη_pos, hpost_seed⟩
  have hrewrite : (seed₃ + βmid) + (τ - βmid) = seed₃ + τ := by
    -- The reseeded suffix endpoint is exactly the original fixed target.
    ring
  simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_mem

/-- Helper for Chapter02 Theorem 2.5.4: the equality-branch midpoint reseeding is impossible,
because its fixed-endpoint bad package yields an inner endpoint that still lies on the original
strict-good prefix and therefore must already have strict slack. -/
lemma midpointReseededEqCapContradiction
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seed₃ seedMid' τ βmid δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseed₃ : seed₃ ∈ Set.Icc (0 : ℝ) αbar)
    (hseed₃_mem :
      A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed₃_lt_initial :
      f (A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hseed₃_cap_le_alpha : seed₃ + τ ≤ αbar)
    (hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_nonneg : 0 ≤ βmid)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    {ηmid : ℝ}
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid'_eq : seedMid' = seed₃ + βmid)
    (hseedMid'_cap_le_alpha : seedMid' + (τ - βmid) ≤ αbar)
    (hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid)) :
    False := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  obtain ⟨τ₂, hτ₂, _, hleft₂, hτ₂_not_lt_initial, _⟩ :=
    fixedEndpointSupFirstBadPackage
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseedMid'_cap_le_alpha hpkg_reseeded
  rcases eq_or_lt_of_le hτ₂.2 with hτ₂_eq_cap | hτ₂_lt_cap
  · have hendpoint_nonmem :
        A k + (seed₃ + τ) • u ∉ initialSublevelSet f A.x0 := by
      -- Reuse the bad package's stored nonmembership after rewriting back to the absolute
      -- endpoint shared with the original prefix.
      exact midpointReseededEndpointNonmem
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seed₃ := seed₃)
        (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hpkg_reseeded
    have hendpoint_mem :
        A k + (seed₃ + τ) • u ∈ initialSublevelSet f A.x0 := by
      -- Route correction: consume only the isolated fixed-target half-radius bridge instead of
      -- rebuilding the transport layer inside this contradiction owner.
      simpa [u] using
        midpointEqCapEndpointMemLocal
          A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
          hαbar_spec hkε hδloc_pos hδloc_spec hseed₃ hseed₃_cap_le_alpha hseed₃_mem
          hseed₃_lt_initial hτ_short hβmid hβmid_prefix hβmid_lt_initial hηmid_pos
          hηmid_extend
    exact False.elim <| hendpoint_nonmem hendpoint_mem
  · have hinner_le_outer : βmid + τ₂ ≤ τ := by
      -- The reseeded obstruction remains inside the original bad-time window.
      linarith [hτ₂.2]
    have hinner_lt_outer : βmid + τ₂ < τ := by
      -- In the strict branch, the inner bad time stays strictly before the outer endpoint.
      linarith [hτ₂_lt_cap, hβmid.2]
    have hinner_mem :
        A k + (seed₃ + (βmid + τ₂)) • u ∈ initialSublevelSet f A.x0 := by
      -- Transport the inner obstruction back to the original strict-left prefix.
      exact hleft (βmid + τ₂) ⟨add_nonneg hβmid_nonneg hτ₂.1.le, hinner_lt_outer.le⟩
        hinner_lt_outer
    have hinner_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) (βmid + τ₂),
          A k + (seed₃ + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
      · -- The endpoint case is exactly the transported inner obstruction.
        simpa [u, hq_eq, add_assoc, add_left_comm, add_comm] using hinner_mem
      · -- Every strict-left point still lies on the original good prefix.
        have hq_lt_tau : q < τ := lt_of_lt_of_le hq_lt hinner_le_outer
        exact hleft q ⟨hq.1, hq_lt_tau.le⟩ hq_lt_tau
    have hinner_lt_delta : βmid + τ₂ < δloc := by
      -- The transported obstruction stays inside the original short-cap radius.
      linarith [hinner_lt_outer, hτ_short.2, hδloc_pos]
    have hinner_lt_initial :
        f (A k + (seed₃ + (βmid + τ₂)) • u) < f A.x0 := by
      -- Strict endpoint slack propagates from the strict-good seed along that recovered prefix.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hseed₃ hseed₃_mem hseed₃_lt_initial
          ⟨add_pos_of_nonneg_of_pos hβmid_nonneg hτ₂.1, hinner_lt_delta⟩ hinner_prefix
    have hrewrite : seedMid' + τ₂ = seed₃ + (βmid + τ₂) := by
      -- Rewrite the reseeded coordinate back to the original absolute one.
      rw [hseedMid'_eq]
      ring
    have hinner_lt_initial' :
        f (A k + (seedMid' + τ₂) • u) < f A.x0 := by
      -- The contradiction must be stated in the reseeded coordinates expected by the package.
      simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hinner_lt_initial
    exact hτ₂_not_lt_initial hinner_lt_initial'

/-- Helper for Chapter02 Theorem 2.5.4: the descended equality branch should already force the
shared endpoint `seedMid + τ₃` back into the initial sublevel set before the fixed-endpoint
package adapter is used again. -/
lemma secondEqCapEndpointMemOfEqCapCase
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedMid τ₃ seed₃ gap₃ δloc τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendpoint_le_alpha : seedMid + τ₃ ≤ αbar)
    (hseed₃ : seed₃ ∈ Set.Icc (0 : ℝ) αbar)
    (hseed₃_mem :
      A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed₃_lt_initial :
      f (A k + seed₃ • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ₃_short : τ₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) gap₃)
    (hτ_eq_gap₃ : τ = gap₃)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seed₃ + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
        A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ₃_not_lt_initial :
      ¬ f (A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkg₄ : badSeedPackage (k := k) A αbar δloc (seedMid + τ₃) seed₃ gap₃)
    (hseedMid_lt_seed₃ : seedMid < seed₃)
    (hgap₃_lt_τ₃ : gap₃ < τ₃) :
    A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hτ₃_target :
      τ₃ ∈ Set.Ioc (seed₃ - seedMid) (min τ₃ (seed₃ - seedMid + δloc / 2)) := by
    simpa using
      (secondEqCapShiftedSeedData
        (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedMid := seedMid)
        (τ₃ := τ₃) (seed₃ := seed₃) (gap₃ := gap₃)
        hpkg₄ hseedMid_lt_seed₃ hgap₃_lt_τ₃).2.2.2.2.2.2.2
  have hgap_target :
      (seed₃ - seedMid) + τ ∈
        Set.Ioc (seed₃ - seedMid) (min τ₃ (seed₃ - seedMid + δloc / 2)) := by
    constructor
    · linarith [hτ.1]
    · refine le_min ?_ ?_
      · have hendpoint₃ : seed₃ + gap₃ = seedMid + τ₃ := by
          rcases hpkg₄ with ⟨_, _, hendpoint₃, _, _, _, _, _⟩
          exact hendpoint₃
        have hτ₃_eq : τ₃ = (seed₃ - seedMid) + τ := by
          rw [hτ_eq_gap₃]
          linarith
        rw [hτ₃_eq]
      · have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
          simpa [hτ_eq_gap₃] using
            (show gap₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2) from hpkg₄.2.1)
        linarith [hτ_short.2]
  have hmid_reseeded :
      let seedMid' : ℝ := (seedMid + (seed₃ - seedMid)) + βmid
      seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
        seedMid' + (τ - βmid) ≤ αbar ∧
        A k + seedMid' • u ∈ initialSublevelSet f A.x0 ∧
        f (A k + seedMid' • u) < f A.x0 ∧
        τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
        (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
          A k + (seedMid' + q) • u ∈ initialSublevelSet f A.x0) := by
    have hleft_shifted :
        ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
          A k + ((seedMid + (seed₃ - seedMid)) + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq hq_lt
      have hshift_eq : seedMid + (seed₃ - seedMid) = seed₃ := by
        ring
      simpa [u, hshift_eq, add_assoc, add_left_comm, add_comm] using hleft q hq hq_lt
    have hβmid_prefix_shifted :
        ∀ q ∈ Set.Icc (0 : ℝ) βmid,
          A k + ((seedMid + (seed₃ - seedMid)) + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      have hshift_eq : seedMid + (seed₃ - seedMid) = seed₃ := by
        ring
      simpa [u, hshift_eq, add_assoc, add_left_comm, add_comm] using hβmid_prefix q hq
    have hβmid_lt_initial_shifted :
        f (A k + ((seedMid + (seed₃ - seedMid)) + βmid) • u) < f A.x0 := by
      -- Rewrite the midpoint strict slack into the shifted coordinate expected by the reseeding API.
      simpa [u, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
    have hτ_shifted :
        τ ∈ Set.Ioc (0 : ℝ) (((seed₃ - seedMid) + τ) - (seed₃ - seedMid)) := by
      simpa [hτ_eq_gap₃] using hτ
    have hseed_shift_eq : seedMid + (seed₃ - seedMid) = seed₃ := by
      ring
    have hseed_shifted :
        seedMid + (seed₃ - seedMid) ∈ Set.Icc (0 : ℝ) αbar := by
      simpa [hseed_shift_eq] using hseed₃
    have hseed_shifted_mem :
        A k + (seedMid + (seed₃ - seedMid)) • u ∈ initialSublevelSet f A.x0 := by
      simpa [u, hseed_shift_eq, add_assoc, add_left_comm, add_comm] using hseed₃_mem
    have hseed_shifted_lt_initial :
        f (A k + (seedMid + (seed₃ - seedMid)) • u) < f A.x0 := by
      simpa [u, hseed_shift_eq, add_assoc, add_left_comm, add_comm] using hseed₃_lt_initial
    -- Package the midpoint reseeding data; the remaining blocker is only the endpoint owner.
    have hgap_target' :
        (seed₃ - seedMid) + τ ∈
          Set.Ioc (seed₃ - seedMid)
            (min (seedMid + τ₃ - seedMid) (seed₃ - seedMid + δloc / 2)) := by
      have hshift_eq : seedMid + τ₃ - seedMid = τ₃ := by
        ring
      simpa [hshift_eq] using hgap_target
    simpa [u, add_assoc, add_left_comm, add_comm] using
      midpointSeedReseededData
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec
        hkε hδloc_pos hδloc_spec hendpoint_le_alpha hseed_shifted hseed_shifted_mem
        hseed_shifted_lt_initial
        hgap_target' hτ_shifted hleft_shifted hβmid hβmid_prefix_shifted
        hβmid_lt_initial_shifted
        hηmid_pos
        (by
          intro q hq
          have hshift_eq : seedMid + (seed₃ - seedMid) = seed₃ := by
            ring
          have hq' : q ∈ Set.Ioc βmid (min τ (βmid + ηmid)) := by
            refine ⟨hq.1, le_min ?_ ?_⟩
            · have hq_le :
                q ≤ ((seed₃ - seedMid) + τ) - (seed₃ - seedMid) :=
                  le_trans hq.2 (min_le_left _ _)
              linarith
            · exact le_trans hq.2 (min_le_right _ _)
          have hηmid_mem :
              A k + ((seedMid + (seed₃ - seedMid)) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈
                initialSublevelSet f A.x0 := by
            simpa [hshift_eq, add_assoc, add_left_comm, add_comm] using hηmid_extend q hq'
          exact hηmid_mem)
  have hβmid_pos : 0 < βmid := by
    -- The midpoint remains strictly to the right of `τ / 2`.
    have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
  have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- In the equality branch, the descended bad time is exactly the residual gap `gap₃`.
    simpa [hτ_eq_gap₃] using
      (show gap₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2) from hpkg₄.2.1)
  let seedMid' : ℝ := (seedMid + (seed₃ - seedMid)) + βmid
  have hmid_reseeded' :
      seedMid' ∈ Set.Icc (0 : ℝ) αbar ∧
        seedMid' + (τ - βmid) ≤ αbar ∧
        A k + seedMid' • u ∈ initialSublevelSet f A.x0 ∧
        f (A k + seedMid' • u) < f A.x0 ∧
        τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) ∧
        (∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
          A k + (seedMid' + q) • u ∈ initialSublevelSet f A.x0) := by
    -- Rewrite the midpoint reseeding data into the concrete absolute seed `seedMid'`.
    simpa [seedMid', u, add_assoc, add_left_comm, add_comm] using hmid_reseeded
  rcases hmid_reseeded' with ⟨hseedMid', hseedMid'_cap_le_alpha, hseedMid'_mem,
    hseedMid'_lt_initial, hshort_gap, hpost_seed⟩
  have hseedMid'_eq : seedMid' = seed₃ + βmid := by
    -- The reseeded midpoint is the descended seed shifted by the midpoint offset `βmid`.
    dsimp [seedMid']
    ring
  have hseed₃_cap_le_alpha : seed₃ + τ ≤ αbar := by
    -- The original seed plus the descended gap reaches the same endpoint as the bad package.
    rcases hpkg₄ with ⟨_, _, hendpoint₃, _, _, _, _, _⟩
    rw [hτ_eq_gap₃]
    linarith
  have hendpoint_reseeded_bad :
      A k + (seedMid' + (τ - βmid)) • u ∉ initialSublevelSet f A.x0 := by
    have hrewrite : seedMid' + (τ - βmid) = seed₃ + gap₃ := by
      rw [hseedMid'_eq]
      rw [hτ_eq_gap₃]
      ring
    -- The reseeded local cap ends at the same bad endpoint as the descended package.
    have hendpoint_nonmem₃ :
        A k + (seed₃ + gap₃) • u ∉ initialSublevelSet f A.x0 := by
      rcases hpkg₄ with ⟨_, _, _, _, _, _, _, hendpoint_nonmem₃⟩
      simpa [u] using hendpoint_nonmem₃
    simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hendpoint_nonmem₃
  have hpkg_reseeded :
      badSeedPackage (k := k) A αbar δloc (seedMid' + (τ - βmid)) seedMid' (τ - βmid) := by
    -- Package the midpoint-reseeded local data as one earlier fixed-endpoint bad package.
    exact midpointReseededBadPackage
      (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seed₃ := seed₃)
      (seedMid' := seedMid') (τ := τ) (βmid := βmid) hseedMid'_eq hseedMid'
      hseedMid'_mem hseedMid'_lt_initial hshort_gap hpost_seed hleft hβmid_pos.le
      hendpoint_reseeded_bad
  exact False.elim <|
    midpointReseededEqCapContradiction
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hseed₃ hseed₃_mem hseed₃_lt_initial
      hseed₃_cap_le_alpha hτ_short hleft hβmid_pos.le hβmid hβmid_prefix
      hβmid_lt_initial hηmid_pos hηmid_extend hseedMid'_eq hseedMid'_cap_le_alpha
      hpkg_reseeded

/-- Helper for Chapter02 Theorem 2.5.4: the descended equality branch should already force the
shared endpoint `seedMid + τ₃` back into the initial sublevel set before the fixed-endpoint
package adapter is used again. -/
lemma secondEqCapEndpointMem
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedMid τ₃ seed₃ gap₃ δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hendpoint_le_alpha : seedMid + τ₃ ≤ αbar)
    (hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar)
    (hseedMid_mem :
      A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseedMid_lt_initial :
      f (A k + seedMid • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ₃_short : τ₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2))
    (hleft₃ :
      ∀ t ∈ Set.Icc (0 : ℝ) τ₃, t < τ₃ →
        A k + (seedMid + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hτ₃_not_lt_initial :
      ¬ f (A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hpkg₄ : badSeedPackage (k := k) A αbar δloc (seedMid + τ₃) seed₃ gap₃)
    (hseedMid_lt_seed₃ : seedMid < seed₃)
    (hgap₃_lt_τ₃ : gap₃ < τ₃) :
    A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- Route correction: the remaining blocker is no longer the outer package adapter. The only
  -- open work is this descended equality branch, now isolated at the exact fixed target
  -- `seedMid + τ₃`.
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hpkg₄_data := hpkg₄
  rcases hpkg₄_data with ⟨_, _, hendpoint₃, _, _, _, _, hendpoint_nonmem₃⟩
  obtain ⟨hseed₃, hcap₃_le_alpha, hseed₃_mem, hseed₃_lt_initial, hgap₃, hseed₃_local⟩ :=
    badSeedPackageLocalCapData
      (A := A) (k := k) (hendAbs_le_alpha := hendpoint_le_alpha) hpkg₄
  obtain ⟨hβ₃_open, hshift_eq, hτ₃_eq_shift, _, _, _, _, _⟩ :=
    secondEqCapShiftedSeedData
      (A := A) (k := k) (αbar := αbar) (δloc := δloc) (seedMid := seedMid)
      (τ₃ := τ₃) (seed₃ := seed₃) (gap₃ := gap₃) hpkg₄ hseedMid_lt_seed₃ hgap₃_lt_τ₃
  have hendpoint_bad₃ :
      A k + (seed₃ + gap₃) • u ∉ initialSublevelSet f A.x0 := by
    simpa [u] using hendpoint_nonmem₃
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseed₃ hcap₃_le_alpha hseed₃_mem hseed₃_lt_initial hgap₃
      hseed₃_local hendpoint_bad₃
  rcases lt_or_eq_of_le hτ.2 with hτ_lt_gap₃ | hτ_eq_gap₃
  · have hτ_abs_lt_outer : (seed₃ - seedMid) + τ < τ₃ := by
      -- The first bad time for the descended package still lies strictly before the original
      -- outer endpoint, so the old strict-left prefix closes this branch immediately.
      rw [hτ₃_eq_shift]
      linarith
    have hτ_outer_mem :
        A k + (seedMid + (τ + (seed₃ - seedMid))) • u ∈ initialSublevelSet f A.x0 := by
      -- Transport the inner first-bad-time endpoint back to the original shifted prefix.
      simpa [add_assoc, add_left_comm, add_comm] using
        hleft₃
          ((seed₃ - seedMid) + τ)
          ⟨add_nonneg hβ₃_open.1.le hτ.1.le, hτ_abs_lt_outer.le⟩
          hτ_abs_lt_outer
    have hτ_mem :
        A k + (seed₃ + τ) • u ∈ initialSublevelSet f A.x0 := by
      have hrewrite : seedMid + (τ + (seed₃ - seedMid)) = seed₃ + τ := by
        ring
      simpa [u, hrewrite, add_assoc, add_left_comm, add_comm] using hτ_outer_mem
    have hτ_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) τ,
          A k + (seed₃ + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
      · -- Close the endpoint case with the transported outer prefix.
        simpa [u, hq_eq] using hτ_mem
      · -- Every strict-left point is already part of the descended package prefix.
        exact hleft q hq hq_lt
    have hτ_lt_delta : τ < δloc := by
      -- The descended first-bad-time endpoint still lies inside the same short cap.
      linarith [hτ.2, hgap₃.2]
    have hτ_lt_initial :
        f (A k + (seed₃ + τ) • u) < f A.x0 := by
      -- Once the endpoint itself is back in the sublevel set, the descended strict-good seed
      -- transfers strict slack to that endpoint.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hseed₃ hseed₃_mem hseed₃_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
    exact False.elim <| hτ_not_lt_initial hτ_lt_initial
  · -- Route correction: isolate the equality branch into its own declaration so the midpoint
    -- reseeding contradiction uses a fresh elaboration budget.
    have hηmid_extend_target :
        ∀ q ∈ Set.Ioc βmid (min τ (βmid + ηmid)),
          A k + (seed₃ + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      intro q hq
      have hq' : q ∈ Set.Ioc βmid (min gap₃ (βmid + ηmid)) := by
        simpa [hτ_eq_gap₃] using hq
      exact hηmid_extend q hq'
    exact secondEqCapEndpointMemOfEqCapCase
      A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
      hαbar_spec hkε hδloc_pos hδloc_spec hendpoint_le_alpha hseed₃ hseed₃_mem
      hseed₃_lt_initial hτ₃_short hleft hτ hτ_eq_gap₃ hβmid hβmid_prefix
      hβmid_lt_initial hηmid_pos hηmid_extend_target hτ₃_not_lt_initial hpkg₄
      hseedMid_lt_seed₃ hgap₃_lt_τ₃

/-- Helper for Chapter02 Theorem 2.5.4: a midpoint first-bad-time package should already force
its endpoint `τ` back into the initial sublevel set. This is the primitive bridge still needed
to remove the remaining owner cycle. -/
lemma shiftedMidpointPackageBridgesTau
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {γ δloc s β t τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hs_le_alpha : s ≤ αbar)
    (hγβ : γ + β ∈ Set.Icc (0 : ℝ) αbar)
    (hseed_mem :
      A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + (γ + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (ht : t ∈ Set.Ioc β (min (s - γ) (β + δloc / 2)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (t - β))
    (hleft :
      ∀ q ∈ Set.Icc (0 : ℝ) τ, q < τ →
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) βmid,
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + ((γ + β) + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ q ∈ Set.Ioc βmid (min (t - β) (βmid + ηmid)),
        A k + ((γ + β) + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + ((γ + β) + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  -- Route correction: keep the midpoint transport and the strict-inner branch here, and isolate
  -- only the equality branch that still needs an earlier fixed-endpoint contradiction owner.
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  by_contra hτ_bad
  let seedMid : ℝ := (γ + β) + βmid
  have hτ_le_cap : τ ≤ t - β := hτ.2
  have hβmid_pos : 0 < βmid := by
    -- The midpoint lies strictly to the right of `τ / 2`.
    have hτ_half_lt_beta : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
    linarith [hτ.1]
  have hshort_gap : τ - βmid ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The residual midpoint gap stays inside the strict half-radius cap.
    exact ⟨(midpointResidualGap_mem_shortCap hβmid).1, (midpointResidualGap_mem_shortCap hβmid).2.le⟩
  have hseedMid : seedMid ∈ Set.Icc (0 : ℝ) αbar := by
    constructor
    · -- The reseeded midpoint parameter remains nonnegative.
      dsimp [seedMid]
      exact add_nonneg hγβ.1 hβmid_pos.le
    · -- The midpoint lies before the concrete target `t`, which itself lies before `s`.
      dsimp [seedMid]
      have hseed_lt_t : γ + β + βmid < γ + t := by
        linarith [hβmid.2, hτ.2]
      have hγt_le_s : γ + t ≤ s := by
        have ht_le_gap : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
        linarith
      exact le_trans hseed_lt_t.le (le_trans hγt_le_s hs_le_alpha)
  have hseedMid_mem :
      A k + seedMid • u ∈ initialSublevelSet f A.x0 := by
    -- The midpoint prefix already certifies the reseeded base point itself.
    simpa [seedMid, u, add_assoc, add_left_comm, add_comm] using
      hβmid_prefix βmid ⟨hβmid_pos.le, le_rfl⟩
  have hseedMid_lt_initial :
      f (A k + seedMid • u) < f A.x0 := by
    -- The midpoint strict slack becomes the reseeded base strict slack.
    simpa [seedMid, u, add_assoc, add_left_comm, add_comm] using hβmid_lt_initial
  have hseedMid_cap_le_alpha : seedMid + (τ - βmid) ≤ αbar := by
    -- The reseeded cap lands back at the same outer endpoint `γ + β + τ`.
    dsimp [seedMid]
    have hseedCap_le_t : γ + β + τ ≤ γ + t := by
      linarith
    have hγt_le_s : γ + t ≤ s := by
      have ht_le_gap : t ≤ s - γ := le_trans ht.2 (min_le_left _ _)
      linarith
    have hrewrite : ((γ + β) + βmid) + (τ - βmid) = γ + β + τ := by
      ring
    rw [hrewrite]
    exact le_trans hseedCap_le_t (le_trans hγt_le_s hs_le_alpha)
  have hpost_seed :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η),
        A k + (seedMid + q) • u ∈ initialSublevelSet f A.x0 := by
    refine ⟨ηmid, hηmid_pos, ?_⟩
    intro q hq
    -- Translate the midpoint neighborhood to the local coordinate anchored at `seedMid`.
    exact postMidpointNeighborhoodToLocalSeed
      (A := A) (k := k) (γ := γ) (β := β) (τ := τ) (βmid := βmid)
      (cap := t - β) (ηmid := ηmid) hτ_le_cap hηmid_extend q hq
  obtain ⟨τ₂, βmid₂, hτ₂, hτ₂_eq, hleft₂, hτ₂_not_lt_initial, hβmid₂, hβmid₂_prefix,
      hβmid₂_lt_initial, η₂, hη₂_pos, hη₂_extend⟩ :=
    seededPrefixFirstBadTimeData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hseedMid hseedMid_cap_le_alpha hseedMid_mem
      hseedMid_lt_initial hshort_gap hpost_seed <| by
        simpa [u, seedMid, add_assoc, add_left_comm, add_comm] using hτ_bad
  rcases eq_or_lt_of_le hτ₂.2 with hτ₂_eq_cap | hτ₂_lt_cap
  · -- Route correction: package the second midpoint data directly as one fixed-endpoint bad-seed
    -- package, then discharge the branch through the fixed-endpoint contradiction owner.
    have hτ₂_short : τ₂ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
      simpa [hτ₂_eq_cap] using hshort_gap
    have hendpoint₂_bad :
        A k + (seedMid + τ₂) • u ∉ initialSublevelSet f A.x0 := by
      simpa [u, seedMid, add_assoc, add_left_comm, add_comm, hτ₂_eq_cap] using hτ_bad
    have hendpoint₂_le_alpha : seedMid + τ₂ ≤ αbar := by
      simpa [hτ₂_eq_cap] using hseedMid_cap_le_alpha
    have hpost_seed₂ :
        ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ₂ η),
          A k + (seedMid + q) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      rcases hpost_seed with ⟨η, hη_pos, hη_mem⟩
      refine ⟨η, hη_pos, ?_⟩
      intro q hq
      have hq' : q ∈ Set.Ioc (0 : ℝ) (min (τ - βmid) η) := by
        simpa [hτ₂_eq_cap] using hq
      simpa [u] using hη_mem q hq'
    obtain ⟨τ₃, seed₃, gap₃, hτ₃, hτ₃_eq, hleft₃, hτ₃_not_lt_initial, hpkg₄,
        hseedMid_lt_seed₃, hgap₃_lt_τ₃⟩ :=
      secondEqCapDescendedPackage
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hseedMid hendpoint₂_le_alpha hseedMid_mem
        hseedMid_lt_initial hτ₂_short hleft₂ hpost_seed₂ hendpoint₂_bad
    have hendpoint₃_le_alpha : seedMid + τ₃ ≤ αbar := by
      -- The descended equality-branch endpoint stays below the same admissible cap.
      exact le_trans (by linarith [hτ₃.2]) hendpoint₂_le_alpha
    have hτ₃_short : τ₃ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
      -- The descended first-bad-time endpoint stays inside the same short half-radius cap.
      refine ⟨hτ₃.1, ?_⟩
      exact le_trans hτ₃.2 hτ₂_short.2
    -- Route correction: the equality branch now targets its own descended fixed endpoint
    -- directly instead of looping back through the later contradiction wrapper.
    have hendpoint₃_mem :
        A k + (seedMid + τ₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      exact secondEqCapEndpointMem
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec hkε hδloc_pos hδloc_spec hendpoint₃_le_alpha hseedMid hseedMid_mem
        hseedMid_lt_initial
        hτ₃_short hleft₃ hτ₃_not_lt_initial hpkg₄ hseedMid_lt_seed₃ hgap₃_lt_τ₃
    have hendpoint₃_eq : seed₃ + gap₃ = seedMid + τ₃ := by
      rcases hpkg₄ with ⟨_, _, hendpoint₃_eq, _, _, _, _, _⟩
      exact hendpoint₃_eq
    have hendpoint₃_mem' :
        A k + (seed₃ + gap₃) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
      simpa [hendpoint₃_eq, add_assoc, add_left_comm, add_comm] using hendpoint₃_mem
    exact badSeedPackageFalseOfEndpointMem (A := A) (hpkg := hpkg₄) hendpoint₃_mem'
  · have hτ₂_abs_lt_τ : βmid + τ₂ < τ := by
      -- A strict inner first-bad-time stays strictly to the left of the outer endpoint `τ`.
      linarith [hτ₂_lt_cap, hβmid.2]
    have hτ₂_abs_prefix :
        ∀ q ∈ Set.Icc (0 : ℝ) (βmid + τ₂),
          A k + ((γ + β) + q) • u ∈ initialSublevelSet f A.x0 := by
      intro q hq
      exact hleft q ⟨hq.1, le_trans hq.2 hτ₂_abs_lt_τ.le⟩
        (lt_of_le_of_lt hq.2 hτ₂_abs_lt_τ)
    have hτ₂_abs_lt_delta : βmid + τ₂ < δloc := by
      -- The absolute inner endpoint still lies inside the quarter-gap radius.
      have hτ_le_half : τ ≤ δloc / 2 := by
        have ht_le_shift : t ≤ β + δloc / 2 := le_trans ht.2 (min_le_right _ _)
        linarith
      have hτ₂_abs_lt_half : βmid + τ₂ < δloc / 2 := lt_of_lt_of_le hτ₂_abs_lt_τ hτ_le_half
      linarith
    have hτ₂_abs_lt_initial :
        f (A k + ((γ + β) + (βmid + τ₂)) • u) < f A.x0 := by
      -- Pull the strict inner endpoint back to the original shifted strict-left prefix.
      simpa [u] using
        shiftedGoodPrefixEndpoint_strictSlack_lt_initial
          A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
          hkε hδloc_spec hγβ hseed_mem hseed_lt_initial
          ⟨add_pos hβmid_pos hτ₂.1, hτ₂_abs_lt_delta⟩ hτ₂_abs_prefix
    have hτ₂_not_lt_initial_abs :
        ¬ f (A k + (seedMid + τ₂) • u) < f A.x0 := by
      simpa [u, seedMid, add_assoc, add_left_comm, add_comm] using hτ₂_not_lt_initial
    exact hτ₂_not_lt_initial_abs <| by
      simpa [u, seedMid, add_assoc, add_left_comm, add_comm] using hτ₂_abs_lt_initial

/-- Helper for Chapter02 Theorem 2.5.4: once a strict-good local seed already has one
strict-good interior point `β` with its verified left prefix and a seeded right extension, the
remaining half-radius cap should be bridged from that midpoint package directly. -/
lemma strictGoodSeedLocalHalfRadiusBridgeCore
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs gap β δloc : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hβ_open : β ∈ Set.Ioo (0 : ℝ) gap)
    (hβ_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) β,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβ_lt_initial :
      f (A k + (seedAbs + β) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hβ_extend :
      ∃ η > 0, ∀ t ∈ Set.Ioc β (min gap (β + η)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Ioc β (min gap (β + δloc / 2)),
      A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro t ht
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  obtain ⟨hseedβ, hseedβ_mem, ht_gap, hseedβ_local⟩ :=
    shiftedStrictGoodSeedTargetData
      (A := A) (k := k) (αbar := αbar) (seedAbs := seedAbs) (gap := gap) (β := β) (t := t)
      (δloc := δloc) hseedAbs hcap_le_alpha hβ_open hβ_prefix hβ_extend ht
  by_contra ht_bad
  obtain ⟨τ, βmid, hτ, hτ_eq, hleft, hτ_not_lt_initial, hβmid, hβmid_prefix,
      hβmid_lt_initial, ηmid, hηmid_pos, hηmid_extend⟩ :=
    strictGoodSeedMidpointData
      A μ αbar ε hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
      hkε hδloc_pos hδloc_spec hcap_le_alpha hseedβ hseedβ_mem hβ_lt_initial hβ_open
      hseedβ_local ht_gap <| by
        simpa [u, add_assoc, add_left_comm, add_comm] using ht_bad
  have hτ_short : τ ∈ Set.Ioc (0 : ℝ) (δloc / 2) := by
    -- The first-bad-time endpoint stays inside the same half-radius cap as the original target.
    refine ⟨hτ.1, ?_⟩
    exact le_trans hτ.2 <| le_trans ht_gap.2 (min_le_right _ _)
  have hτ_lt_delta : τ < δloc := by
    -- The half-radius bound is the only arithmetic needed to invoke strict endpoint slack.
    linarith [hτ_short.2, hδloc_pos]
  have hseedβ_localτ :
      ∃ η > 0, ∀ q ∈ Set.Ioc (0 : ℝ) (min τ η),
        A k + ((seedAbs + β) + q) • u ∈ initialSublevelSet f A.x0 := by
    rcases hseedβ_local with ⟨η, hη_pos, hη_extend⟩
    refine ⟨η, hη_pos, ?_⟩
    intro q hq
    have hq_shift :
        q ∈ Set.Ioc (0 : ℝ) (min (gap - β) η) := by
      refine ⟨hq.1, le_min ?_ ?_⟩
      · have ht_gap_le : t - β ≤ gap - β := le_trans ht_gap.2 (min_le_left _ _)
        exact le_trans (le_trans hq.2 (min_le_left _ _)) (le_trans hτ.2 ht_gap_le)
      · exact le_trans hq.2 (min_le_right _ _)
    -- Restrict the shifted local neighborhood from the original target cap down to the midpoint
    -- endpoint `τ`.
    exact hη_extend q hq_shift
  have hτ_mem :
      A k + ((seedAbs + β) + τ) • u ∈ initialSublevelSet f A.x0 := by
    -- Route correction: the owner cycle is cut here by isolating the primitive midpoint bridge.
    simpa [u] using
      shiftedMidpointPackageBridgesTau
        A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hαbar_spec
        hkε hδloc_pos hδloc_spec hcap_le_alpha hseedβ hseedβ_mem hβ_lt_initial
        (by simpa using ht) hτ
        hleft hβmid hβmid_prefix hβmid_lt_initial hηmid_pos hηmid_extend
  have hτ_prefix :
      ∀ q ∈ Set.Icc (0 : ℝ) τ,
        A k + ((seedAbs + β) + q) • u ∈ initialSublevelSet f A.x0 := by
    intro q hq
    rcases eq_or_lt_of_le hq.2 with hq_eq | hq_lt
    · -- The missing midpoint bridge closes the endpoint itself.
      simpa [hq_eq] using hτ_mem
    · -- Every strict-left point still comes from the first-bad-time prefix.
      exact hleft q hq hq_lt
  have hτ_lt_initial :
      f (A k + ((seedAbs + β) + τ) • u) < f A.x0 := by
    -- Once the endpoint is back in the sublevel set, the original strict-good seed transfers
    -- strict slack all the way to `τ`.
    simpa [u] using
      shiftedGoodPrefixEndpoint_strictSlack_lt_initial
        A μ αbar ε δloc hε hRule h_hasGradient hμ h_angle hgrad_ne hεpos hαbar_spec
        hkε hδloc_spec hseedβ hseedβ_mem hβ_lt_initial ⟨hτ.1, hτ_lt_delta⟩ hτ_prefix
  exact hτ_not_lt_initial hτ_lt_initial

/-- Helper for Theorem 2 5 4: the midpoint witness on a strict-good suffix already forces the
corresponding fixed endpoint back into the initial sublevel set. This is the endpoint
specialization of `strictGoodSeedLocalHalfRadiusBridgeCore`. -/
lemma postMidpointEndpointMem
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hεpos : 0 < ε)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {seedAbs gap δloc τ βmid ηmid : ℝ}
    (hδloc_pos : 0 < δloc)
    (hδloc_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ δloc →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 4)
    (hseedAbs : seedAbs ∈ Set.Icc (0 : ℝ) αbar)
    (hcap_le_alpha : seedAbs + gap ≤ αbar)
    (hseed_mem :
      A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hseed_lt_initial :
      f (A k + seedAbs • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) gap)
    (hleft :
      ∀ t ∈ Set.Icc (0 : ℝ) τ, t < τ →
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid : βmid ∈ Set.Ioo (max (τ / 2) (τ - δloc / 2)) τ)
    (hβmid_prefix :
      ∀ t ∈ Set.Icc (0 : ℝ) βmid,
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0)
    (hβmid_lt_initial :
      f (A k + (seedAbs + βmid) • ((‖A.d k‖)⁻¹ • A.d k)) < f A.x0)
    (hηmid_pos : 0 < ηmid)
    (hηmid_extend :
      ∀ t ∈ Set.Ioc βmid (min gap (βmid + ηmid)),
        A k + (seedAbs + t) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    A k + (seedAbs + τ) • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  have hβmid_open : βmid ∈ Set.Ioo (0 : ℝ) gap := by
    refine ⟨?_, ?_⟩
    · have hτ_half_lt_βmid : τ / 2 < βmid := lt_of_le_of_lt (le_max_left _ _) hβmid.1
      linarith [hτ.1]
    · exact lt_of_lt_of_le hβmid.2 hτ.2
  have hτ_target : τ ∈ Set.Ioc βmid (min gap (βmid + δloc / 2)) := by
    refine ⟨hβmid.2, le_min hτ.2 ?_⟩
    have hτ_minus_lt_βmid : τ - δloc / 2 < βmid :=
      lt_of_le_of_lt (le_max_right _ _) hβmid.1
    have hτ_lt_shift : τ < βmid + δloc / 2 := by
      linarith
    exact hτ_lt_shift.le
  exact strictGoodSeedLocalHalfRadiusBridgeCore
    A μ αbar ε hε hRule h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
    hαbar_spec
    hkε hδloc_pos hδloc_spec hseedAbs hcap_le_alpha hseed_mem hseed_lt_initial hβmid_open
    hβmid_prefix hβmid_lt_initial ⟨ηmid, hηmid_pos, hηmid_extend⟩ τ hτ_target


end Theorem254Acyclic

end Theorem254
