/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5
import ReasLib.Analysis.Convex.StrongConvex.Seminorm
import ReasLib.Analysis.Convex.StrongConvex.Minimizer
import ReasLib.Analysis.Convex.StrongConvex.FirstOrder

open scoped Gradient

noncomputable section

universe u

/- Definition 2.14 is source-facing in the strong-convexity domain on real vector spaces equipped
with an arbitrary seminorm.

Sampled owner-style declarations:
* mathlib `UniformConvexOn`
* mathlib `StrongConvexOn`
* mathlib `strongConvexOn_iff_convex`
* project `ConvexOn.lower_tangent_plane` in `Definition_2_2`

Source/core/bridge triage:
* source-facing: `StrongConvexOnWith p μ Q f`, which keeps the textbook seminorm `p` explicit
* core/canonical: `StrongConvexOn Q μ f` in the ambient-norm specialization
  `p = normSeminorm`
* bridge/view: `strongConvexOnWith_normSeminorm_iff`

Primitive data:
* convexity of `Q`
* positivity of `μ`
* the `p`-strong segment inequality
* for the finite-dimensional ambient-norm bridge, the extra separation hypothesis
  `[Seminorm.IsNorm p]`
* for minimizer existence on closed feasible sets, continuity of `f` on `Q`

Derived API:
* the convexity consequence `StrongConvexOnWith.convexOn`
* over real normed spaces, the ambient-norm bridge to `StrongConvexOn`
* over finite-dimensional real normed spaces, the bridge
  `StrongConvexOnWith.exists_pos_strongConvexOn`
* on closed nonempty feasible sets in finite-dimensional real normed spaces, the
  unique-minimizer theorem
  `StrongConvexOnWith.existsUnique_isMinOn_of_isClosed`
* over complete real inner-product spaces, the lower tangent quadratic bound under an explicit
  gradient witness for both `StrongConvexOnWith` and its ambient-norm owner `StrongConvexOn`,
  together with the quadratic-growth corollaries at a feasible minimizer
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_14.lean: Definition 2.14. -/
#check (@_root_.StrongConvexOnWith :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E],
    Seminorm ℝ E → ℝ → Set E → (E → ℝ) → Prop)

#check (@_root_.StrongConvexOnWith.convexOn :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Seminorm ℝ E} {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith p μ Q f → ConvexOn ℝ Q f)

#check (@_root_.StrongConvexOnWith.nonneg_combo_inter :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {p : Seminorm ℝ E}
    {Q₁ Q₂ : Set E} {f₁ f₂ : E → ℝ} {μ₁ μ₂ α β : ℝ},
    StrongConvexOnWith p μ₁ Q₁ f₁ → StrongConvexOnWith p μ₂ Q₂ f₂ →
    0 ≤ α → 0 ≤ β → 0 < α * μ₁ + β * μ₂ →
    StrongConvexOnWith p (α * μ₁ + β * μ₂) (Q₁ ∩ Q₂) (α • f₁ + β • f₂))

#check (@_root_.StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Seminorm ℝ E} {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith p μ Q f → ∀ {xStar : E}, xStar ∈ Q → IsMinOn f Q xStar →
    ∀ x : E, x ∈ Q → f x ≥ f xStar + (μ / 2) * (p (x - xStar)) ^ (2 : ℕ))

#check (@_root_.strongConvexOnWith_normSeminorm_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith (normSeminorm ℝ E) μ Q f ↔ 0 < μ ∧ StrongConvexOn Q μ f)

#check (@_root_.StrongConvexOnWith.exists_pos_strongConvexOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith p μ Q f → ∃ ν > 0, StrongConvexOn Q ν f)

/- Theorem 2.32. -/
#check (@_root_.StrongConvexOnWith.existsUnique_isMinOn_of_isClosed :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith p μ Q f → ContinuousOn f Q → Q.Nonempty → IsClosed Q →
    ∃! xStar : E, xStar ∈ Q ∧ IsMinOn f Q xStar)

#check (@_root_.StrongConvexOnWith.lower_tangent_quadratic :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith p μ Q f → ∀ {x y : E}, x ∈ Q → y ∈ Q →
    HasGradientAt f (∇ f x) x →
    f y ≥ f x + inner ℝ (∇ f x) (y - x) + (μ / 2) * (p (y - x)) ^ 2)

#check (@_root_.StrongConvexOnWith.lower_tangent_quadratic_of_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith p μ Q f → ∀ {x y g : E}, x ∈ Q → y ∈ Q → HasGradientAt f g x →
    f y ≥ f x + inner ℝ g (y - x) + (μ / 2) * (p (y - x)) ^ 2)

#check (@_root_.StrongConvexOn.lower_tangent_quadratic_of_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOn Q μ f → ∀ {x y g : E}, x ∈ Q → y ∈ Q → HasGradientAt f g x →
    f y ≥ f x + inner ℝ g (y - x) + (μ / 2) * ‖y - x‖ ^ (2 : ℕ))

section Normed

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : ℝ} {Q : Set E} {f : E → ℝ}

scoped[StrongConvex] notation:50 f:50 " ∈ " "𝓛^1[" μ:50 "]" =>
  StrongConvexOnWith (normSeminorm ℝ _) μ Set.univ f

open scoped StrongConvex

/-- Whole-space membership in the source class `𝓛^1[μ]` is exactly the positive-parameter part
of the canonical owner `StrongConvexOn Set.univ μ`. -/
theorem mem_strongConvexClass_iff :
    f ∈ 𝓛^1[μ] ↔ 0 < μ ∧ StrongConvexOn Set.univ μ f := by
  simpa using
    (strongConvexOnWith_normSeminorm_iff :
      f ∈ 𝓛^1[μ] ↔ 0 < μ ∧ StrongConvexOn Set.univ μ f)

end Normed
