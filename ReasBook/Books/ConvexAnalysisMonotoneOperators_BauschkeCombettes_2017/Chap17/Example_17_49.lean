/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Definition_2_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap08.Definition_8_7

universe u

open ERealFunction

section Algebraic

variable {H : Type u} [AddCommMonoid H] [Module ℝ H]

-- Proof sketch: apply the canonical scalar owner `Even.convexOn_pow` to `t ↦ t ^ 2` on `ℝ`, then
-- compose with the linear owner `f` via `ConvexOn.comp_linearMap`.
/-- Example 17.49 (1): if `g = f^2` for a real linear functional `f`, then `g` is convex on the
whole space. -/
theorem convexOn_univ_sq_linearForm (f : H →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x : H ↦ (f x) ^ 2) := by
  simpa only [Set.preimage_univ, Function.comp_def] using
    (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap f

-- Proof sketch: this is the direct specialization of the canonical owner theorem
-- `Function.effectiveDomain_toEReal` to the quadratic `x ↦ (f x)^2`.
/-- Example 17.49 (2): after coercion to `]-∞,+∞]`, the square `g = f^2` has full domain. -/
theorem effectiveDomain_sq_linearForm_toEReal_eq_univ (f : H →ₗ[ℝ] ℝ) :
    effectiveDomain ((fun x : H ↦ (f x) ^ 2).toEReal) = Set.univ :=
  Function.effectiveDomain_toEReal _

end Algebraic

section Gateaux

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

-- Proof sketch: along every line through the origin, the restriction of `x ↦ (f x)^2` is the
-- scalar quadratic `t ↦ (t * f y)^2`, whose derivative at `0` is `0`.
/-- Example 17.49 (3): the square `g = f^2` is Gâteaux differentiable at `0`. -/
theorem gateauxDifferentiableAt_sq_linearForm_zero (f : H →ₗ[ℝ] ℝ) :
    GateauxDifferentiableAt (fun x : H ↦ (f x) ^ 2) (0 : H) := by
  refine ⟨0, hasRadialSegmentsAt_univ 0, fun y ↦ ?_⟩
  -- Along the line in the direction `y` the function is `α ↦ (α * f y) ^ 2`.
  have hline : (fun α : ℝ ↦ (f (0 + α • y)) ^ 2) = fun α : ℝ ↦ (α * f y) ^ 2 := by
    funext α
    rw [zero_add, map_smul, smul_eq_mul]
  have hderiv : HasDerivAt (fun α : ℝ ↦ (α * f y) ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (f y)).fun_pow 2
  change HasDerivWithinAt (fun α : ℝ ↦ (f (0 + α • y)) ^ 2) 0 (Set.Ioi 0) 0
  rw [hline]
  exact hderiv.hasDerivWithinAt

end Gateaux

section LowerSemicontinuity

variable {H : Type u} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]

-- Proof sketch: the direct `EReal`-valued coercion `x ↦ ((f x)^2 : EReal)` is nonnegative
-- everywhere, so every strict lower bound of its value `0` at the origin is automatically
-- satisfied on all neighborhoods of `0`.
/-- Example 17.49 (4): after coercion to `]-∞,+∞]`, the square `g = f^2` is lower
semicontinuous at `0`. -/
theorem lowerSemicontinuousAt_sq_linearForm_zero (f : H →ₗ[ℝ] ℝ) :
    LowerSemicontinuousAt (fun x : H ↦ ((f x) ^ 2 : EReal)) (0 : H) := by
  intro a ha
  have ha0 : a < 0 := by simpa using ha
  refine Filter.Eventually.of_forall fun x ↦ ha0.trans_le ?_
  change (0 : EReal) ≤ (f x : EReal) ^ 2
  rw [← EReal.coe_pow]
  exact EReal.coe_nonneg.2 (sq_nonneg _)

end LowerSemicontinuity

section Normed

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

-- Proof sketch: if `x ↦ (f x)^2` were continuous at `0`, then some neighborhood of `0` would make
-- `|f x|^2` uniformly small, hence `|f x|` uniformly bounded. A linear map that is bounded on a
-- neighborhood of `0` is continuous at `0`, contradicting the hypothesis.
/-- Example 17.49 (5): if `f` is not continuous at `0`, then `g = f^2` is not continuous at `0`. -/
theorem not_continuousAt_sq_linearForm_zero_of_not_continuousAt_zero (f : H →ₗ[ℝ] ℝ)
    (hfdisc : ¬ ContinuousAt f (0 : H)) :
    ¬ ContinuousAt (fun x : H ↦ (f x) ^ 2) (0 : H) := by
  intro hsq
  refine hfdisc ?_
  -- Continuity of the square gives continuity of `|f|`, and `f 0 = 0`.
  have habs : ContinuousAt (fun x : H ↦ |f x|) 0 := by
    simpa only [Real.sqrt_sq_eq_abs] using hsq.sqrt
  rw [ContinuousAt, map_zero, abs_zero] at habs
  rw [ContinuousAt, map_zero, tendsto_zero_iff_abs_tendsto_zero]
  exact habs

-- Proof sketch: Fréchet differentiability at a point implies continuity there. Apply this to
-- `g = f^2` and use the previous clause to rule out continuity at the origin.
/-- Example 17.49 (6): if `f` is not continuous at `0`, then `g = f^2` is not Fréchet
differentiable at `0`. -/
theorem not_differentiableAt_sq_linearForm_zero_of_not_continuousAt_zero (f : H →ₗ[ℝ] ℝ)
    (hfdisc : ¬ ContinuousAt f (0 : H)) :
    ¬ DifferentiableAt ℝ (fun x : H ↦ (f x) ^ 2) (0 : H) := fun hdiff ↦
  not_continuousAt_sq_linearForm_zero_of_not_continuousAt_zero f hfdisc hdiff.continuousAt

end Normed
