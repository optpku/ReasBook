/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.LineSearchDerivCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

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
    hGradAt.hasDerivAt_lineSearchObjective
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

end Theorem254
