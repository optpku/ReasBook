/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_2_7_SmoothnessCost

/-!
# Exercise 15.2.6: choosing the smoothness parameter `y` in (15.5)

After (15.5), set `μ := log y`, `A := log p log log p`, `S₁ := A/μ + 2μ` and `S₂ := 3μ`, and
ignore the `o(1)` terms. Minimizing `max{S₁, S₂}` over `μ > 0` uses that `S₁` is minimized at
`μ = (A/2)^{1/2}`, where `S₁ = 2√2 · A^{1/2}` and `S₂ = (3/√2) · A^{1/2} < S₁`, so the maximizing
branch at that point is `S₁` and the resulting smoothness parameter is
`y = exp[(1/√2)(log p log log p)^{1/2}]`.

The `o(1)`-free cost `max{S₁, S₂}` is owned by `Ch15.smoothnessCost`; its body contains the source
branches `S₁ = A/μ + 2μ` and `S₂ = 3μ` verbatim.
-/

namespace Ch15

public section

/-- **Exercise 15.2.6 (1).** The `S₁` branch `A/μ + 2μ` is minimized on `μ > 0` at
`μ = √(A/2)`. -/
theorem s₁_isMinOn {A : ℝ} (hA : 0 < A) :
    IsMinOn (fun μ ↦ A / μ + 2 * μ) (Set.Ioi 0) (Real.sqrt (A / 2)) :=
  sorry

/-- **Exercise 15.2.6 (2).** At `μ = √(A/2)` the `S₁` branch equals `2√2 · A^{1/2}`. -/
theorem s₁_value_at_optimum {A : ℝ} (hA : 0 < A) :
    A / Real.sqrt (A / 2) + 2 * Real.sqrt (A / 2) = 2 * Real.sqrt 2 * Real.sqrt A :=
  sorry

/-- **Exercise 15.2.6 (3).** At `μ = √(A/2)` the `S₂` branch `3μ` equals `(3/√2) · A^{1/2}`. -/
theorem s₂_value_at_optimum {A : ℝ} (hA : 0 < A) :
    3 * Real.sqrt (A / 2) = 3 / Real.sqrt 2 * Real.sqrt A :=
  sorry

/-- **Exercise 15.2.6 (4).** At `μ = √(A/2)` the `S₂` branch is strictly smaller than the `S₁`
branch. -/
theorem s₂_lt_s₁_at_optimum {A : ℝ} (hA : 0 < A) :
    3 * Real.sqrt (A / 2) < A / Real.sqrt (A / 2) + 2 * Real.sqrt (A / 2) :=
  sorry

/-- **Exercise 15.2.6 (5).** Because `S₂ < S₁` at `μ = √(A/2)`, the `o(1)`-free cost
`max{S₁, S₂} = smoothnessCost · A` equals `2√2 · A^{1/2}` there. -/
theorem s_max_value_at_optimum {A : ℝ} (hA : 0 < A) :
    smoothnessCost (Real.sqrt (A / 2)) A = 2 * Real.sqrt 2 * Real.sqrt A :=
  sorry

/-- **Exercise 15.2.6 (6).** Since `S₂ < S₁` at `μ = √(A/2)`, the point `μ = √(A/2)` globally
minimizes `max{S₁, S₂}` on `μ > 0`. -/
theorem smoothnessCost_isMinOn {A : ℝ} (hA : 0 < A) :
    IsMinOn (fun μ ↦ smoothnessCost μ A) (Set.Ioi 0) (Real.sqrt (A / 2)) :=
  sorry

/-- **Exercise 15.2.6 (7).** The exponent `μ = (A/2)^{1/2}` is `(1/√2) · A^{1/2}`. -/
theorem s_optimum_eq {A : ℝ} (hA : 0 < A) :
    Real.sqrt (A / 2) = 1 / Real.sqrt 2 * Real.sqrt A :=
  sorry

/-- **Exercise 15.2.6 (8).** With `A = log p log log p`, the chosen smoothness parameter is
`y = exp[(1/√2)(log p log log p)^{1/2}]`: the two exponents are equal. -/
theorem s_smoothnessParameter_exponent {p : ℕ} (hp : 2 ≤ p) :
    Real.sqrt (Real.log p * Real.log (Real.log p) / 2) =
      1 / Real.sqrt 2 * Real.sqrt (Real.log p * Real.log (Real.log p)) :=
  sorry

end

end Ch15
