/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_3

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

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
