/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Proposition_29_35

open ERealFunction
open SetValuedOperator
open scoped BigOperators ERealFunction.ProductL2 EuclideanSpace InnerProductSpace Pointwise

/-- The separable weighted quadratic
`x ↦ (1 / 2) * ∑ i, α i * |x i|^2` on `ℝ^N`. -/
noncomputable def weighted_coordinate_quadratic
    {N : ℕ+} (α : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * ∑ i, α i * |x i| ^ 2

/-- Evaluating `weighted_coordinate_quadratic` expands to the displayed coordinate sum. -/
@[simp] theorem weighted_coordinate_quadratic_apply
    {N : ℕ+} (α : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    weighted_coordinate_quadratic α x = (1 / 2 : ℝ) * ∑ i, α i * |x i| ^ 2 := rfl

/-- The weighted quadratic is continuous on `ℝ^N`. -/
theorem weighted_coordinate_quadratic_continuous
    {N : ℕ+} (α : Fin N → ℝ) :
    Continuous (weighted_coordinate_quadratic α) := by
  unfold weighted_coordinate_quadratic
  fun_prop

/-- Coordinatewise nonnegative weights make `weighted_coordinate_quadratic` convex on `ℝ^N`. -/
theorem weighted_coordinate_quadratic_convexOn
    {N : ℕ+} (α : Fin N → ℝ) (hα : ∀ i, 0 ≤ α i) :
    ConvexOn ℝ Set.univ (weighted_coordinate_quadratic α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have h : ∑ i, α i * (a * x i + (1 - a) * y i) ^ 2 ≤
      a * ∑ i, α i * x i ^ 2 + (1 - a) * ∑ i, α i * y i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [mul_nonneg (hα i) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i)))]
  simp only [weighted_coordinate_quadratic_apply, sq_abs, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linarith

/-- The coordinate system
`ξ_i = ζ_i - (f x - ζ) α_i ξ_i` attached to the weighted quadratic of Example 29.36. -/
def weighted_coordinate_quadratic_system
    {N : ℕ+} (α : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) (ζ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ i, x i = z i - (weighted_coordinate_quadratic α x - ζ) * α i * x i

/-- Evaluating the weighted-coordinate system at a fixed index recovers the displayed equation. -/
theorem weighted_coordinate_quadratic_system_apply
    {N : ℕ+} {α : Fin N → ℝ} {z : EuclideanSpace ℝ (Fin N)} {ζ : ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    (hsys : weighted_coordinate_quadratic_system α z ζ x) (i : Fin N) :
    x i = z i - (weighted_coordinate_quadratic α x - ζ) * α i * x i :=
  hsys i

/-- The subgradient inclusion from Proposition 29.35, specialized to the weighted quadratic,
rewrites as the displayed coordinate system of Example 29.36. -/
theorem weighted_coordinate_quadratic_system_of_mem_subgradient_translate
    {N : ℕ+} (α : Fin N → ℝ) (z x : EuclideanSpace ℝ (Fin N)) (ζ : ℝ)
    (hsub :
      z ∈ ({x} : Set (EuclideanSpace ℝ (Fin N))) +
        (weighted_coordinate_quadratic α x - ζ) •
          ((∂ (weighted_coordinate_quadratic α).toEReal) x)) :
    weighted_coordinate_quadratic_system α z ζ x := by
  obtain ⟨x', hx', _, ⟨v, hv, rfl⟩, hsum⟩ := Set.mem_add.1 hsub
  rw [Set.mem_singleton_iff.1 hx'] at hsum
  -- Testing the subgradient inequality along the `i`th axis identifies the `i`th coordinate.
  have hcoord : ∀ i, v i = α i * x i := by
    intro i
    have hquad : ∀ t : ℝ, 0 ≤ α i / 2 * (t * t) + (α i * x i - v i) * t + 0 := by
      intro t
      have h : (⟪x + t • EuclideanSpace.single i (1 : ℝ) - x, v⟫_ℝ : EReal) +
          ((weighted_coordinate_quadratic α x : ℝ) : EReal) ≤
            ((weighted_coordinate_quadratic α
              (x + t • EuclideanSpace.single i (1 : ℝ)) : ℝ) : EReal) :=
        (mem_subdifferential_iff _ _ _).1 hv _
      have hreal : ⟪x + t • EuclideanSpace.single i (1 : ℝ) - x, v⟫_ℝ +
          weighted_coordinate_quadratic α x ≤
            weighted_coordinate_quadratic α (x + t • EuclideanSpace.single i (1 : ℝ)) := by
        exact_mod_cast h
      rw [add_sub_cancel_left, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one,
        one_mul] at hreal
      have hdiff : weighted_coordinate_quadratic α (x + t • EuclideanSpace.single i (1 : ℝ)) -
          weighted_coordinate_quadratic α x = α i * x i * t + α i / 2 * (t * t) := by
        rw [weighted_coordinate_quadratic_apply, weighted_coordinate_quadratic_apply, ← mul_sub,
          ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp only [sq_abs, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
            smul_eq_mul]
          ring
        · intro j _ hj
          simp [hj]
        · simp
      linarith
    have h := discrim_le_zero hquad
    rw [discrim, mul_zero, sub_zero] at h
    have hzero : α i * x i - v i = 0 := by
      nlinarith [sq_nonneg (α i * x i - v i)]
    linarith
  intro i
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w i) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoord i] at h
  linarith

/-- Proposition 29.35 specialized to the weighted quadratic: coordinatewise nonnegative weights
already suffice for the first coordinate of the metric projection of `(z, ζ)` onto the epigraph to
satisfy the source coordinate system. -/
theorem weighted_coordinate_quadratic_projection_fst_mem_system_of_not_mem_epigraph
    {N : ℕ+} (α : Fin N → ℝ) (hα : ∀ i, 0 ≤ α i)
    (z : EuclideanSpace ℝ (Fin N)) (ζ : ℝ)
    (hz : (z, ζ) ∉ epigraph (weighted_coordinate_quadratic α).toEReal.asEReal) :
    weighted_coordinate_quadratic_system α z ζ
      (P[epigraph (weighted_coordinate_quadratic α).toEReal.asEReal,
        isChebyshev_epigraph_of_continuous_convex
          (weighted_coordinate_quadratic α)
          (weighted_coordinate_quadratic_continuous α)
          (weighted_coordinate_quadratic_convexOn α hα)] (z, ζ)).1 := by
  let p :=
    P[epigraph (weighted_coordinate_quadratic α).toEReal.asEReal,
      isChebyshev_epigraph_of_continuous_convex
        (weighted_coordinate_quadratic α)
        (weighted_coordinate_quadratic_continuous α)
        (weighted_coordinate_quadratic_convexOn α hα)] (z, ζ)
  simpa [p] using
    weighted_coordinate_quadratic_system_of_mem_subgradient_translate α z p.1 ζ
      (projection_fst_mem_subgradient_translate_of_not_mem_epigraph
        (weighted_coordinate_quadratic α)
        (weighted_coordinate_quadratic_continuous α)
        (weighted_coordinate_quadratic_convexOn α hα)
        z ζ hz)

/-- Example 29.36 (1): for the weighted quadratic
`f x = (1 / 2) * ∑ i, α i * |x i|^2` on `ℝ^N`, once Proposition 29.35 provides a solution
`x̄` of the system `ξ_i = ζ_i - (f x̄ - ζ) α_i ξ_i`, setting `η = f x̄`
yields the coordinate formula; the strict positivity from the source is stronger than needed here,
and coordinatewise nonnegative weights already suffice together with `ζ < η`:
`x̄_i = z_i / (((η - ζ) * α_i) + 1)` for every coordinate `i`, i.e. equation `(29.63)`. -/
theorem weighted_coordinate_quadratic_solution_eq_div
    {N : ℕ+} (α : Fin N → ℝ) (hα : ∀ i, 0 ≤ α i)
    (z : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) (xbar : EuclideanSpace ℝ (Fin N))
    (η : ℝ) (hη : η = weighted_coordinate_quadratic α xbar)
    (hζη : ζ < η)
    (hsys : weighted_coordinate_quadratic_system α z ζ xbar) (i : Fin N) :
    xbar i = z i / (((η - ζ) * α i) + 1) := by
  have h := hsys i
  rw [← hη] at h
  have hpos : 0 < (η - ζ) * α i + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hζη.le) (hα i)) one_pos
  rw [eq_div_iff hpos.ne']
  linear_combination h

/-- Example 29.36 (1), vector form: the solution coordinates are exactly the reciprocally scaled
data `z_i / (((η - ζ) * α_i) + 1)`. -/
theorem weighted_coordinate_quadratic_solution_eq_fun
    {N : ℕ+} (α : Fin N → ℝ) (hα : ∀ i, 0 ≤ α i)
    (z : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) (xbar : EuclideanSpace ℝ (Fin N))
    (η : ℝ) (hη : η = weighted_coordinate_quadratic α xbar)
    (hζη : ζ < η)
    (hsys : weighted_coordinate_quadratic_system α z ζ xbar) :
    xbar = fun i ↦ z i / (((η - ζ) * α i) + 1) := by
  ext i
  simpa using weighted_coordinate_quadratic_solution_eq_div α hα z ζ xbar η hη hζη hsys i

/-- Example 29.36 (2): with `η = f x̄` and the coordinate identity `(29.63)`, the weighted
quadratic value rewrites as the scalar equation
`η = (1 / 2) * ∑ i, α i * (z_i / (((η - ζ) * α_i) + 1))^2`, i.e. equation `(29.64)`. -/
theorem weighted_coordinate_quadratic_eta_eq
    {N : ℕ+} (α : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) (xbar : EuclideanSpace ℝ (Fin N))
    (η : ℝ) (hη : η = weighted_coordinate_quadratic α xbar)
    (hcoord : ∀ i, xbar i = z i / (((η - ζ) * α i) + 1)) :
    η = (1 / 2 : ℝ) * ∑ i, α i * (z i / (((η - ζ) * α i) + 1)) ^ 2 := by
  calc η = weighted_coordinate_quadratic α xbar := hη
    _ = (1 / 2 : ℝ) * ∑ i, α i * (z i / (((η - ζ) * α i) + 1)) ^ 2 := by
      rw [weighted_coordinate_quadratic_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, hcoord i]
