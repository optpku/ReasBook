/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_13
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.Closedness
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.HessianBounds

/-!
Reusable convexity and boundedness bridges for anchored lower level sets from Chapter01
Theorem 1.3.19.
-/

universe u

section

namespace lowerLevelSetOn

section Theorem1319

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `x0 ∈ S`, `S` is open and convex, `f` is twice continuously differentiable on `S`, and
the Hessian of `f` has a uniform positive lower bound on all of `S`, then the anchored lower
level set `lowerLevelSetOn S f x0` is convex. -/
theorem convex_lowerLevelSetOn_of_hasHessianLowerBoundOn
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hx0 : x0 ∈ S)
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Convex ℝ (lowerLevelSetOn S f x0) := by
  rcases hLower with ⟨m, hm, hBound⟩
  rcases
      (exists_strongConvexOn_iff_iteratedFDeriv_uniformly_pos
        (S := S) (f := f) hS_open hS_convex hC2).2
        ⟨m, hm, by simpa [HasHessianLowerBoundOn] using hBound⟩ with
    ⟨c, hc, hStrong⟩
  -- A positive strong-convexity modulus already implies ordinary convexity on `S`.
  have hConv : ConvexOn ℝ S f := by
    exact (strongConvexOn_zero).1 (hStrong.mono hc.le)
  -- Then the anchored lower level set is the usual convex sublevel set of a convex function.
  simpa [lowerLevelSetOn] using hConv.convex_le (f x0)

/-- Compatibility alias for the same domain-wide positive-Hessian convexity bridge. -/
abbrev convex_lowerLevelSetOn_of_hessian_uniformly_pos
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hx0 : x0 ∈ S)
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Convex ℝ (lowerLevelSetOn S f x0) :=
  convex_lowerLevelSetOn_of_hasHessianLowerBoundOn
    S f x0 hx0 hS_open hS_convex hC2 hLower

/-- Auxiliary bridge: the same corrected domain-wide Hessian lower bound forces boundedness of
the anchored lower level set `lowerLevelSetOn S f x0`. -/
theorem bounded_lowerLevelSetOn_of_hessian_uniformly_pos
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hx0 : x0 ∈ S)
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) := by
  rcases hLower with ⟨m, hm, hBound⟩
  rcases
      (exists_strongConvexOn_iff_iteratedFDeriv_uniformly_pos
        (S := S) (f := f) hS_open hS_convex hC2).2
        ⟨m, hm, by simpa [HasHessianLowerBoundOn] using hBound⟩ with
    ⟨c, hc, hStrong⟩
  have hDiff : DifferentiableOn ℝ f S := hC2.differentiableOn two_ne_zero
  rcases
      (exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
        (S := S) (f := f) hS_open hS_convex hDiff).1
        ⟨c, hc, hStrong⟩ with
    ⟨c', hc', hSupport⟩
  -- Specialize the strong support inequality at the base point `x0`.
  refine (Metric.isBounded_iff_subset_closedBall x0).2 ?_
  refine ⟨2 * ‖gradient f x0‖ / c', ?_⟩
  intro y hy
  have hyS : y ∈ S := hy.1
  have hyLe : f y ≤ f x0 := hy.2
  have hSupportAtX0 := hSupport x0 hx0 y hyS
  have hQuad :
      inner ℝ (gradient f x0) (y - x0) + (c' / 2) * ‖y - x0‖ ^ (2 : ℕ) ≤ 0 := by
    linarith
  have hInner :
      -(‖gradient f x0‖ * ‖y - x0‖) ≤ inner ℝ (gradient f x0) (y - x0) := by
    exact neg_le_of_abs_le (abs_real_inner_le_norm (gradient f x0) (y - x0))
  -- The linear term is controlled by Cauchy-Schwarz, so the quadratic term bounds the radius.
  have hMul :
      c' * ‖y - x0‖ ≤ 2 * ‖gradient f x0‖ := by
    have hyNormNonneg : 0 ≤ ‖y - x0‖ := norm_nonneg _
    have hGradNormNonneg : 0 ≤ ‖gradient f x0‖ := norm_nonneg _
    nlinarith [hQuad, hInner]
  have hDist :
      ‖y - x0‖ ≤ 2 * ‖gradient f x0‖ / c' := by
    apply (le_div_iff₀ hc').2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hMul
  -- Convert the norm estimate into closed-ball membership.
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa using hDist

end Theorem1319

/-- Auxiliary repaired boundedness bridge: despite the legacy compatibility name, boundedness is
proved on the mathematically correct domain-wide surface where `S` is open and convex and the
Hessian of `f` has a uniform positive lower bound on all of `S`. -/
theorem bounded_lowerLevelSetOn_of_hasLowerLevelHessianLowerBound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {x0 : E}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) := by
  -- Route correction: the lower-level-only theorem surface is false, so forward to the repaired
  -- domain-wide boundedness bridge instead.
  exact bounded_lowerLevelSetOn_of_hessian_uniformly_pos S f x0 hx0 hS_open hS_convex hC2 hLower

/-- Auxiliary corrected boundedness bridge: if `x0 ∈ S`, `S` is open and convex, `f` is twice
continuously differentiable on `S`, and the Hessian of `f` has a uniform positive lower bound on
all of `S`, then the anchored lower level set `lowerLevelSetOn S f x0` is bounded. -/
theorem bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {x0 : E}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) := by
  -- This compatibility name is just the core boundedness theorem above.
  exact bounded_lowerLevelSetOn_of_hessian_uniformly_pos S f x0 hx0 hS_open hS_convex hC2 hLower

/-- Auxiliary corrected bridge: if `x0 ∈ S`, `S` is open and convex, `f` is twice continuously
differentiable on `S`, and the Hessian of `f` has a uniform positive lower bound on all of `S`,
then the anchored lower level set `lowerLevelSetOn S f x0` is bounded and convex, and it is
closed in the subtype topology on `S`. Ambient closedness follows from
`bounded_closed_convex_of_hasHessianLowerBoundOn` once `S` is also closed. -/
theorem bounded_isClosedSubtype_convex_of_hasHessianLowerBoundOn
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {x0 : E}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) ∧
      IsClosed ({y : S | f y ≤ f x0} : Set S) ∧
      Convex ℝ (lowerLevelSetOn S f x0) := by
  -- Assemble the three corrected consequences without reopening the analytic proof.
  refine ⟨?_, ?_, ?_⟩
  · exact bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn hx0 hS_open hS_convex hC2 hLower
  · exact lowerLevelSetOn.isClosed_subtype hC2
  · exact convex_lowerLevelSetOn_of_hasHessianLowerBoundOn S f x0 hx0 hS_open hS_convex hC2 hLower

/-- Auxiliary corrected ambient-closedness bridge: if `x0 ∈ S`, `S` is open, closed, and convex,
`f` is twice continuously differentiable on `S`, and the Hessian of `f` has a uniform positive
lower bound on all of `S`, then `lowerLevelSetOn S f x0` is a bounded closed convex set in the
ambient space. -/
theorem bounded_closed_convex_of_hasHessianLowerBoundOn
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {x0 : E}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_closed : IsClosed S)
    (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) ∧
      IsClosed (lowerLevelSetOn S f x0) ∧
      Convex ℝ (lowerLevelSetOn S f x0) := by
  -- Promote the subtype-closedness package to ambient closedness using `IsClosed S`.
  refine ⟨?_, ?_, ?_⟩
  · exact bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn hx0 hS_open hS_convex hC2 hLower
  · exact isClosed_lowerLevelSetOn_of_isClosed S f x0 hS_closed hC2.continuousOn
  · exact convex_lowerLevelSetOn_of_hasHessianLowerBoundOn S f x0 hx0 hS_open hS_convex hC2 hLower

end lowerLevelSetOn

end
