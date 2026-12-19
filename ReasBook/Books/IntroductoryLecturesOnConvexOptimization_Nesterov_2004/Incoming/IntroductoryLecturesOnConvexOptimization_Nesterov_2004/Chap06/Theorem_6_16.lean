/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Hessian.Segment
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Theorem_6_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Algorithm_6_6

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped BigOperators ConstrainedArgmin Gradient WeightSequenceNotation WithTopConvexAnalysis

universe u

namespace SecondOrderLocalModel

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Theorem 6.16 lies in the Chapter 6 second-order composite trust-region domain.

Mandatory owner-style sampling before refining:
- `CompositeTrustRegionContractionMethod` in `Algorithm_6_6`, the chapter's recursive owner for
  method `(6.4.50)`;
- `secondOrderTaylorModelAt` in `Chap01/Definition_1_4_17`, the canonical quadratic Taylor-model
  owner;
- `contractedCompositeSecondOrderModel` in `Algorithm_6_6`, the chapter owner of the contracted
  quadratic composite subproblem;
- `ConditionalGradientContraction.estimatingFunctionalSequence` in `Theorem_6_14`, the chapter
  owner for recursive estimating-function families.

Best owner abstraction:
- source-facing: this theorem's second-order estimating function, error recursion, and
  second-order optimality measure on the finite feasible domain;
- core/canonical: `CompositeTrustRegionContractionMethod`, `secondOrderTaylorModelAt`,
  `contractedCompositeSecondOrderModel`, and
  `ConditionalGradientContraction.estimatingFunctionalSequence`;
- bridge/view: the finite-value representative `withTopRealPart problem.nonsmoothPart` and the
  iterate restriction to `Q ∩ dom Ψ`.

Primitive data:
- the ambient composite problem `problem`;
- the initial feasible point `x0`;
- the recursive method owner `method : CompositeTrustRegionContractionMethod problem x0`.

Derived API:
- the specialized estimating sequence for the initial model
  `f + withTopRealPart Ψ`;
- the recursive second-order error term;
- the source-facing second-order optimality measure on `Q ∩ dom Ψ`. -/

/-- The increment added at step `t + 1` to the second-order error term `\hat C_{ν,t}`. -/
def secondOrderErrorIncrement
    (a : ℕ → ℝ) (L Hν D : ℝ) (ν : Set.Icc (0 : ℝ) 1) (t : ℕ) : ℝ :=
  (a (t + 1) * a (t + 1) / A[a]((t + 1))) *
      (Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) +
    (a (t + 1) * a (t + 1) / ((2 : ℝ) * A[a]((t + 1)))) * L * D * D

/-- Expanding `secondOrderErrorIncrement a L Hν D ν t` gives the `H_ν D^{2+ν}` and `L D^2`
contributions added at step `t + 1`, with the canonical Chapter 6 denominator `A[a](t + 1)`. -/
theorem secondOrderErrorIncrement_apply
    (a : ℕ → ℝ) (L Hν D : ℝ) (ν : Set.Icc (0 : ℝ) 1) (t : ℕ) :
    secondOrderErrorIncrement a L Hν D ν t =
      (a (t + 1) * a (t + 1) / A[a]((t + 1))) *
          (Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) +
        (a (t + 1) * a (t + 1) / ((2 : ℝ) * A[a]((t + 1)))) * L * D * D :=
  rfl

/-- The recursive error term `\hat C_{ν,t}` for the second-order local-model method, using the
canonical accumulated weights `A[a](t)`. -/
def secondOrderError
    (initialError : ℝ) (a : ℕ → ℝ) (L Hν D : ℝ) (ν : Set.Icc (0 : ℝ) 1) : ℕ → ℝ
  | 0 => initialError
  | t + 1 => secondOrderError initialError a L Hν D ν t +
      secondOrderErrorIncrement a L Hν D ν t

/-- The second-order error term starts from the prescribed initial gap. -/
theorem secondOrderError_zero
    (initialError : ℝ) (a : ℕ → ℝ) (L Hν D : ℝ) (ν : Set.Icc (0 : ℝ) 1) :
    secondOrderError initialError a L Hν D ν 0 = initialError :=
  rfl

/-- The recursive step for `\hat C_{ν,t}` adds the increment from
`secondOrderErrorIncrement a L Hν D ν t`. -/
theorem secondOrderError_succ
    (initialError : ℝ) (a : ℕ → ℝ) (L Hν D : ℝ) (ν : Set.Icc (0 : ℝ) 1) (t : ℕ) :
    secondOrderError initialError a L Hν D ν (t + 1) =
      secondOrderError initialError a L Hν D ν t +
        secondOrderErrorIncrement a L Hν D ν t :=
  rfl

/-- The second-order optimality measure `θ(x)` is the maximal decrease predicted by the canonical
second-order Taylor model of `f` plus the regularizer gap at a finite feasible point
`x ∈ Q ∩ dom Ψ`, recorded in `EReal` so the owner remains faithful even when the supremum is not
bounded above in `ℝ`. -/
def secondOrderOptimalityMeasure
    (Q : Set E) (f : E → ℝ) (Ψ : E → WithTop ℝ) :
    ((Q ∩ dom Ψ : Set E)) → EReal :=
  fun x ↦
    sSup ((fun y : E ↦
      (((f x + withTopRealPart Ψ x) -
            (secondOrderTaylorModelAt f x y + withTopRealPart Ψ y) : ℝ) : EReal)) ''
      (Q ∩ dom Ψ))

namespace SecondOrderOptimalityMeasureNotation

/- Source-facing Lean notation for the textbook second-order optimality measure `θ(x)` with the
ambient feasible set and composite objective data fixed by the surrounding context. -/
scoped notation:max "θ[" Q ", " f ", " Ψ "](" x:arg ")" =>
  secondOrderOptimalityMeasure Q f Ψ x

end SecondOrderOptimalityMeasureNotation

open scoped SecondOrderOptimalityMeasureNotation

/-- Expanding `θ[Q, f, Ψ](x)` gives the defining `EReal` supremum of the canonical second-order
Taylor-model decrease over the finite feasible domain `Q ∩ dom Ψ`. -/
theorem secondOrderOptimalityMeasure_def
    (Q : Set E) (f : E → ℝ) (Ψ : E → WithTop ℝ) (x : (Q ∩ dom Ψ : Set E)) :
    θ[Q, f, Ψ](x) =
      sSup ((fun y : E ↦
        (((f x + withTopRealPart Ψ x) -
              (secondOrderTaylorModelAt f x y + withTopRealPart Ψ y) : ℝ) : EReal)) ''
        (Q ∩ dom Ψ)) :=
  rfl

section Method

variable {problem : CompositeConvexMinimizationProblem E} {x0 : problem.feasibleSet}

/-- Every iterate lies in the finite-value domain `Q ∩ dom Ψ`, because the method stays in `Q`
and `Ψ` is finite on `Q` by the owner hypothesis `ClosedConvexOn Q Ψ`. -/
theorem iterate_mem_optimalityDomain
    (method : CompositeTrustRegionContractionMethod problem x0) (t : ℕ) :
    method t ∈ problem.feasibleSet ∩ dom problem.nonsmoothPart := by
  exact ⟨method.iterates_mem_feasibleSet t,
    problem.nonsmoothPart_closedConvex.subset_withTopEffectiveDomain
      (method.iterates_mem_feasibleSet t)⟩

/-- The estimating sequence `φ_t` attached to Algorithm 6.6, obtained by specializing the
chapter owner `estimatingFunctionalSequence` to the initial model
`f + withTopRealPart Ψ`. -/
def estimatingFunction
    (method : CompositeTrustRegionContractionMethod problem x0) (a : ℕ → ℝ) :
    ℕ → E → ℝ :=
  ConditionalGradientContraction.estimatingFunctionalSequence
    a
    (fun x ↦ problem.smoothPart x + withTopRealPart problem.nonsmoothPart x)
    problem.smoothPart
    (fun x ↦ InnerProductSpace.toDualMap ℝ E (∇ problem.smoothPart x))
    (withTopRealPart problem.nonsmoothPart)
    method

/-- The estimating sequence starts from `φ₀(x) = a₀ \bar f(x)`. -/
theorem estimatingFunction_zero
    (method : CompositeTrustRegionContractionMethod problem x0) (a : ℕ → ℝ) :
    estimatingFunction method a 0 =
      fun x ↦ a 0 * (problem.smoothPart x + withTopRealPart problem.nonsmoothPart x) :=
  rfl

/-- The recursive step of the estimating sequence is
`φ_{t+1}(x) = φ_t(x) + a_{t+1} [f(x_t) + ⟪∇ f(x_t), x - x_t⟫ + Ψ(x)]`. -/
theorem estimatingFunction_succ
    (method : CompositeTrustRegionContractionMethod problem x0) (a : ℕ → ℝ) (t : ℕ) :
    estimatingFunction method a (t + 1) =
      fun x ↦
        estimatingFunction method a t x +
          a (t + 1) *
            (problem.smoothPart (method t) +
              inner ℝ (∇ problem.smoothPart (method t)) (x - method t) +
              withTopRealPart problem.nonsmoothPart x) :=
  rfl

/-- The canonical error sequence `\hat C_{ν,t}` anchored at the baseline point `xStar`. -/
def errorTerm
    (method : CompositeTrustRegionContractionMethod problem x0) (a : ℕ → ℝ)
    (xStar : E) (L Hν D : ℝ) (ν : Set.Icc (0 : ℝ) 1) : ℕ → ℝ :=
  secondOrderError
    (a 0 *
      ((problem.smoothPart (method 0) + withTopRealPart problem.nonsmoothPart (method 0)) -
        (problem.smoothPart xStar + withTopRealPart problem.nonsmoothPart xStar)))
    a L Hν D ν

/-- Expanding `errorTerm method a xStar L Hν D ν` gives the recursive second-order error term
starting from the weighted initial objective gap at `x₀` relative to `xStar`. -/
theorem errorTerm_def
    (method : CompositeTrustRegionContractionMethod problem x0) (a : ℕ → ℝ)
    (xStar : E) (L Hν D : ℝ) (ν : Set.Icc (0 : ℝ) 1) :
    errorTerm method a xStar L Hν D ν =
      secondOrderError
        (a 0 *
          ((problem.smoothPart (method 0) + withTopRealPart problem.nonsmoothPart (method 0)) -
            (problem.smoothPart xStar + withTopRealPart problem.nonsmoothPart xStar)))
        a L Hν D ν :=
  rfl

/-- Helper for Theorem 6.16: every successor iterate lies within `τ_t D` of the current iterate,
because Algorithm 6.6 keeps the next point in the contracted feasible set. -/
private lemma secondOrderSuccessorNormLeStepSizeMulDiameter
    (method : CompositeTrustRegionContractionMethod problem x0) {D : ℝ}
    (hdiam :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet → ‖x - y‖ ≤ D)
    (t : ℕ) :
    ‖method (t + 1) - method t‖ ≤ method.stepSize t * D := by
  let τ := method.stepSize t
  have hτ_nonneg : 0 ≤ τ := (method.stepSize_mem_Ioc t).1.le
  rcases (mem_contractedFeasibleSet_iff.mp
    (method.iterates_succ_mem_and_isMinOn t).1) with ⟨y, hy, hyEq⟩
  -- Rewrite the successor displacement through the contracted-feasible-set witness.
  calc
    ‖method (t + 1) - method t‖ = ‖τ • (y - method t)‖ := by
      rw [hyEq]
      dsimp [τ]
      simp [sub_eq_add_neg, smul_add, add_smul, add_left_comm, add_comm]
    _ = τ * ‖y - method t‖ := by
      simpa [Real.norm_of_nonneg hτ_nonneg] using norm_smul τ (y - method t)
    _ ≤ τ * D := by
      exact mul_le_mul_of_nonneg_left (hdiam hy (method.iterates_mem_feasibleSet t)) hτ_nonneg

/-- Helper for Theorem 6.16: a uniform real bound on the quadratic comparison gap packages
directly into an `EReal` upper bound for `θ[problem.feasibleSet, problem.smoothPart,
problem.nonsmoothPart](method t)`. -/
private lemma secondOrderOptimalityMeasure_le_of_realBound
    (method : CompositeTrustRegionContractionMethod problem x0) (t : ℕ) {B : ℝ}
    (hB :
      ∀ y : E, y ∈ problem.feasibleSet →
        (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (secondOrderTaylorModelAt problem.smoothPart (method t) y +
              withTopRealPart problem.nonsmoothPart y) ≤
          B) :
    θ[problem.feasibleSet, problem.smoothPart, problem.nonsmoothPart](
        ⟨method t, iterate_mem_optimalityDomain method t⟩) ≤
      (B : EReal) := by
  -- Rewrite `θ` to its defining supremum and bound each feasible-domain term by the same real
  -- constant `B`.
  rw [secondOrderOptimalityMeasure_def]
  refine sSup_le ?_
  intro y hy
  rcases hy with ⟨z, hz, rfl⟩
  change (((problem.smoothPart (method t) +
        withTopRealPart problem.nonsmoothPart (method t) -
          (secondOrderTaylorModelAt problem.smoothPart (method t) z +
            withTopRealPart problem.nonsmoothPart z) : ℝ) : EReal)) ≤
      (B : EReal)
  exact_mod_cast hB z hz.1

/-- Helper for Theorem 6.16: the successor accumulated weight splits as
`A[a](t + 1) = A[a](t) + a (t + 1)`. -/
private lemma accumulatedWeights_succ
    (a : ℕ → ℝ) (t : ℕ) :
    accumulatedWeights a (t + 1) = A[a](t) + a (t + 1) := by
  -- Expand both accumulated weights and peel off the last summand.
  rw [accumulatedWeights_apply, accumulatedWeights_apply, Finset.sum_range_succ]

/-- Helper for Theorem 6.16: positive weights force every accumulated weight `A[a](t)` to be
strictly positive. -/
private lemma accumulatedWeights_pos
    (a : ℕ → ℝ) (ha_pos : ∀ t : ℕ, 0 < a t) :
    ∀ t : ℕ, 0 < A[a](t) := by
  intro t
  induction t with
  | zero =>
      -- At the initial index, the accumulated weight is exactly `a₀`.
      simpa [accumulatedWeights_apply] using ha_pos 0
  | succ t ih =>
      -- Each successor accumulated weight adds the positive term `a_{t+1}`.
      rw [accumulatedWeights_succ]
      linarith [ih, ha_pos (t + 1)]

/-- Helper for Theorem 6.16: after rewriting `τ[a](t) = a (t + 1) / A[a](t + 1)`, multiplying a
convex-combination step by `A[a](t + 1)` recovers the canonical weighted successor form. -/
private lemma successor_weighted_average_rescaling
    (a : ℕ → ℝ) (ha_pos : ∀ t : ℕ, 0 < a t) (t : ℕ) (u v : ℝ) :
    accumulatedWeights a (t + 1) * ((1 - τ[a](t)) * u + τ[a](t) * v) =
      accumulatedWeights a t * u + a (t + 1) * v := by
  have hA_pos : 0 < accumulatedWeights a (t + 1) :=
    accumulatedWeights_pos a ha_pos (t + 1)
  have hA_ne : accumulatedWeights a (t + 1) ≠ 0 := hA_pos.ne'
  -- Route correction: rewrite the coefficient once, then clear the denominator by field
  -- arithmetic instead of repeatedly normalizing `τ[a](t)` in the main proof.
  rw [weightCoefficient_apply]
  field_simp [hA_ne]
  rw [accumulatedWeights_succ]
  ring_nf

/-- Helper for Theorem 6.16: the weighted quadratic successor increment is exactly
`(a (t + 1)^2 / (2 * A[a](t + 1))) * L * D^2`. -/
private lemma weightCoefficient_square_rescaling
    (a : ℕ → ℝ) (ha_pos : ∀ t : ℕ, 0 < a t) (L D : ℝ) (t : ℕ) :
    accumulatedWeights a (t + 1) *
        ((τ[a](t)) ^ (2 : ℕ) * ((L / 2) * D * D)) =
      (a (t + 1) * a (t + 1) / ((2 : ℝ) * accumulatedWeights a (t + 1))) * L * D * D := by
  have hA_pos : 0 < accumulatedWeights a (t + 1) :=
    accumulatedWeights_pos a ha_pos (t + 1)
  have hA_ne : accumulatedWeights a (t + 1) ≠ 0 := hA_pos.ne'
  -- Rewrite `τ_t` by its defining quotient and clear denominators once.
  rw [weightCoefficient_apply]
  field_simp [hA_ne]

/-- Helper for Theorem 6.16: since `τ[a](t) ∈ (0, 1]`, its `2 + ν` power is bounded by `τ[a](t)^2`
for every `ν ∈ [0, 1]`. -/
private lemma weightCoefficient_rpow_le_sq
    (a : ℕ → ℝ) (ha_pos : ∀ t : ℕ, 0 < a t) (ν : Set.Icc (0 : ℝ) 1) (t : ℕ) :
    Real.rpow (τ[a](t)) (2 + (ν : ℝ)) ≤ (τ[a](t)) ^ (2 : ℕ) := by
  have hA_pos : 0 < accumulatedWeights a (t + 1) :=
    accumulatedWeights_pos a ha_pos (t + 1)
  have hτ_pos : 0 < τ[a](t) := by
    rw [weightCoefficient_apply]
    exact div_pos (ha_pos (t + 1)) hA_pos
  have hτ_nonneg : 0 ≤ τ[a](t) := hτ_pos.le
  have hτ_le_one : τ[a](t) ≤ 1 := by
    rw [weightCoefficient_apply]
    refine (div_le_one hA_pos).2 ?_
    have hAprev_nonneg : 0 ≤ accumulatedWeights a t :=
      (accumulatedWeights_pos a ha_pos t).le
    rw [accumulatedWeights_succ]
    linarith [ha_pos (t + 1), hAprev_nonneg]
  have hν_nonneg : 0 ≤ (ν : ℝ) := ν.2.1
  have hpow_le_one : Real.rpow (τ[a](t)) (ν : ℝ) ≤ 1 := by
    exact Real.rpow_le_one hτ_nonneg hτ_le_one hν_nonneg
  have hpow_two : Real.rpow (τ[a](t)) (2 : ℝ) = (τ[a](t)) ^ (2 : ℕ) := by
    simpa using (Real.rpow_natCast (τ[a](t)) 2)
  have hsplit :
      Real.rpow (τ[a](t)) (2 + (ν : ℝ)) =
        (τ[a](t)) ^ (2 : ℕ) * Real.rpow (τ[a](t)) (ν : ℝ) := by
    calc
      Real.rpow (τ[a](t)) (2 + (ν : ℝ)) =
          Real.rpow (τ[a](t)) (2 : ℝ) * Real.rpow (τ[a](t)) (ν : ℝ) := by
            simpa using (Real.rpow_add hτ_pos (2 : ℝ) (ν : ℝ))
      _ = (τ[a](t)) ^ (2 : ℕ) * Real.rpow (τ[a](t)) (ν : ℝ) := by
            rw [hpow_two]
  rw [hsplit]
  nlinarith

/-- Helper for Theorem 6.16: after weakening `τ[a](t)^(2 + ν)` to `τ[a](t)^2`, multiplying by
`A[a](t + 1)` yields the exact `Hν D^(2+ν)` term in `secondOrderErrorIncrement`. -/
private lemma weightCoefficient_holder_rescaling
    (a : ℕ → ℝ) (ha_pos : ∀ t : ℕ, 0 < a t)
    (Hν D : ℝ) (ν : Set.Icc (0 : ℝ) 1)
    (hHν_nonneg : 0 ≤ Hν) (hD_nonneg : 0 ≤ D) (t : ℕ) :
    accumulatedWeights a (t + 1) *
        (((Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) *
            Real.rpow (τ[a](t)) (2 + (ν : ℝ))) : ℝ) ≤
      (a (t + 1) * a (t + 1) / accumulatedWeights a (t + 1)) *
        (Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) := by
  have hA_nonneg : 0 ≤ accumulatedWeights a (t + 1) :=
    (accumulatedWeights_pos a ha_pos (t + 1)).le
  have hconst_nonneg :
      0 ≤ Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
    have hν1_pos : 0 < 1 + (ν : ℝ) := by
      linarith [ν.2.1]
    have hν2_pos : 0 < 2 + (ν : ℝ) := by
      linarith [ν.2.1]
    have hdenom_pos : 0 < ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
      positivity
    have hrpow_nonneg : 0 ≤ Real.rpow D (2 + (ν : ℝ)) := Real.rpow_nonneg hD_nonneg _
    positivity
  have hpow_le := weightCoefficient_rpow_le_sq a ha_pos ν t
  have hmul_le :
      accumulatedWeights a (t + 1) *
          (((Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) *
              Real.rpow (τ[a](t)) (2 + (ν : ℝ))) : ℝ) ≤
        accumulatedWeights a (t + 1) *
          (((Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) *
              (τ[a](t)) ^ (2 : ℕ)) : ℝ) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hconst_nonneg) hA_nonneg
  have hA_pos : 0 < accumulatedWeights a (t + 1) :=
    accumulatedWeights_pos a ha_pos (t + 1)
  have hA_ne : accumulatedWeights a (t + 1) ≠ 0 := hA_pos.ne'
  have hrewrite :
      accumulatedWeights a (t + 1) *
          (((Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) *
              (τ[a](t)) ^ (2 : ℕ)) : ℝ) =
        (a (t + 1) * a (t + 1) / accumulatedWeights a (t + 1)) *
          (Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) := by
    rw [weightCoefficient_apply]
    field_simp [hA_ne]
  exact hmul_le.trans_eq hrewrite

/-- Helper for Theorem 6.16: evaluating the frozen quadratic model at the contracted comparison
point produces the affine model plus the explicit `L D^2 τ_t^2 / 2` error term. -/
private lemma contractedSecondOrderModel_le_affineModel_addQuadraticError
    (method : CompositeTrustRegionContractionMethod problem x0) {L D : ℝ}
    (hdiam :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet → ‖x - y‖ ≤ D)
    (h_hessian_bound : ∀ t : ℕ, ‖hessian problem.smoothPart (method t)‖ ≤ L)
    (t : ℕ) {x : E} (hx : x ∈ problem.feasibleSet) :
    let τ := method.stepSize t
    let z : E := (1 - τ) • method t + τ • x
    secondOrderTaylorModelAt problem.smoothPart (method t) z +
        withTopRealPart problem.nonsmoothPart z ≤
      (1 - τ) *
          (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) +
        τ *
          (problem.smoothPart (method t) +
            inner ℝ (∇ problem.smoothPart (method t)) (x - method t) +
            withTopRealPart problem.nonsmoothPart x) +
        (L / 2) * τ ^ (2 : ℕ) * D * D := by
  set τ := method.stepSize t
  set z : E := (1 - τ) • method t + τ • x
  let d : E := x - method t
  have hτ_nonneg : 0 ≤ τ := by
    simpa [τ] using (method.stepSize_mem_Ioc t).1.le
  have hτ_le_one : τ ≤ 1 := by
    simpa [τ] using (method.stepSize_mem_Ioc t).2
  have h_one_sub_nonneg : 0 ≤ 1 - τ := sub_nonneg.mpr hτ_le_one
  have hsum_tau : 1 - τ + τ = 1 := by ring
  have hD_nonneg : 0 ≤ D := by
    have hzero := hdiam (method.iterates_mem_feasibleSet t) (method.iterates_mem_feasibleSet t)
    simpa using hzero
  have hL_nonneg : 0 ≤ L := by
    exact le_trans (norm_nonneg _) (h_hessian_bound t)
  have hz_sub : z - method t = τ • d := by
    -- Normalize the contracted point to a scalar multiple of the feasible direction.
    simp [z, d, sub_eq_add_neg, smul_add, add_smul, smul_sub, add_assoc, add_left_comm, add_comm]
  have hz_linear :
      inner ℝ (∇ problem.smoothPart (method t)) (z - method t) =
        τ * inner ℝ (∇ problem.smoothPart (method t)) d := by
    -- The linear Taylor term scales exactly with the contraction factor.
    rw [hz_sub]
    rw [inner_smul_right]
  have hpsi :
      withTopRealPart problem.nonsmoothPart z ≤
        (1 - τ) * withTopRealPart problem.nonsmoothPart (method t) +
          τ * withTopRealPart problem.nonsmoothPart x := by
    -- Convexity controls the finite real part of the nonsmooth term at the contracted point.
    simpa [z] using
      problem.nonsmoothPart_closedConvex.convexOn_withTopRealPart.2
        (method.iterates_mem_feasibleSet t) hx h_one_sub_nonneg hτ_nonneg hsum_tau
  have hd_norm_le : ‖d‖ ≤ D := by
    simpa [d] using hdiam hx (method.iterates_mem_feasibleSet t)
  have hquad_core :
      inner ℝ (hessian problem.smoothPart (method t) d) d ≤ L * D * D := by
    have hnorm_le :
        ‖hessian problem.smoothPart (method t) d‖ ≤ L * ‖d‖ := by
      calc
        ‖hessian problem.smoothPart (method t) d‖ ≤
            ‖hessian problem.smoothPart (method t)‖ * ‖d‖ :=
          (hessian problem.smoothPart (method t)).le_opNorm d
        _ ≤ L * ‖d‖ := by
          exact mul_le_mul_of_nonneg_right (h_hessian_bound t) (norm_nonneg d)
    have hnorm_inner :
        ‖inner ℝ (hessian problem.smoothPart (method t) d) d‖ ≤
          ‖hessian problem.smoothPart (method t) d‖ * ‖d‖ := by
      exact norm_inner_le_norm (hessian problem.smoothPart (method t) d) d
    have habs :
        |inner ℝ (hessian problem.smoothPart (method t) d) d| ≤ L * ‖d‖ * ‖d‖ := by
      calc
        |inner ℝ (hessian problem.smoothPart (method t) d) d| ≤
            ‖hessian problem.smoothPart (method t) d‖ * ‖d‖ :=
          by simpa [Real.norm_eq_abs] using hnorm_inner
        _ ≤ (L * ‖d‖) * ‖d‖ := by
          exact mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg d)
        _ = L * ‖d‖ * ‖d‖ := by ring
    have hinner_le :
        inner ℝ (hessian problem.smoothPart (method t) d) d ≤ L * ‖d‖ * ‖d‖ := by
      exact le_trans (le_abs_self _) habs
    have hsq_le : ‖d‖ * ‖d‖ ≤ D * D := by
      nlinarith [hd_norm_le, hD_nonneg, norm_nonneg d]
    nlinarith [hinner_le, hsq_le, hL_nonneg]
  have hquad :
      (1 / 2 : ℝ) *
          inner ℝ (hessian problem.smoothPart (method t) (z - method t)) (z - method t) ≤
        (L / 2) * τ ^ (2 : ℕ) * D * D := by
    have hscale :
        inner ℝ (hessian problem.smoothPart (method t) (z - method t)) (z - method t) =
          τ ^ (2 : ℕ) * inner ℝ (hessian problem.smoothPart (method t) d) d := by
      rw [hz_sub]
      rw [map_smul, inner_smul_left, inner_smul_right]
      simpa [pow_two, mul_assoc]
    rw [hscale]
    nlinarith [hquad_core, hτ_nonneg]
  -- Combine the exact Taylor expansion, convexity of `Ψ`, and the operator-norm quadratic bound.
  calc
    secondOrderTaylorModelAt problem.smoothPart (method t) z +
        withTopRealPart problem.nonsmoothPart z =
      problem.smoothPart (method t) +
        inner ℝ (∇ problem.smoothPart (method t)) (z - method t) +
        (1 / 2 : ℝ) *
          inner ℝ (hessian problem.smoothPart (method t) (z - method t)) (z - method t) +
        withTopRealPart problem.nonsmoothPart z := by
          rw [secondOrderTaylorModelAt_apply]
    _ ≤
      problem.smoothPart (method t) +
        τ * inner ℝ (∇ problem.smoothPart (method t)) d +
        (L / 2) * τ ^ (2 : ℕ) * D * D +
        ((1 - τ) * withTopRealPart problem.nonsmoothPart (method t) +
          τ * withTopRealPart problem.nonsmoothPart x) := by
          rw [hz_linear]
          linarith
    _ =
      (1 - τ) *
          (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) +
        τ *
          (problem.smoothPart (method t) +
            inner ℝ (∇ problem.smoothPart (method t)) (x - method t) +
            withTopRealPart problem.nonsmoothPart x) +
        (L / 2) * τ ^ (2 : ℕ) * D * D := by
          dsimp [d]
          ring

/-- Helper for Theorem 6.16: the minimizer of the contracted quadratic composite subproblem can
be read on the finite real Taylor-model surface once both points are known to lie in `dom Ψ`. -/
private lemma contractedCompositeModel_realMinBridge
    (method : CompositeTrustRegionContractionMethod problem x0) (t : ℕ) {z : E}
    (hz : z ∈ contractedFeasibleSet problem.feasibleSet (method t) (method.stepSize t)) :
    secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
        withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
      secondOrderTaylorModelAt problem.smoothPart (method t) z +
        withTopRealPart problem.nonsmoothPart z := by
  have hnext_dom :
      method (t + 1) ∈ dom problem.nonsmoothPart :=
    problem.nonsmoothPart_closedConvex.subset_withTopEffectiveDomain
      (method.iterates_mem_feasibleSet (t + 1))
  have hz_mem : z ∈ problem.feasibleSet := by
    rcases mem_contractedFeasibleSet_iff.mp hz with ⟨y, hy, rfl⟩
    have hτ := method.stepSize_mem_Ioc t
    -- The contracted feasible set is built from feasible convex combinations.
    simpa [AffineMap.lineMap_apply_module] using
      problem.feasibleSet_convex.lineMap_mem
        (method.iterates_mem_feasibleSet t) hy ⟨hτ.1.le, hτ.2⟩
  have hz_dom :
      z ∈ dom problem.nonsmoothPart :=
    problem.nonsmoothPart_closedConvex.subset_withTopEffectiveDomain hz_mem
  have hmin_withTop :=
    (isMinOn_iff.mp (method.iterates_succ_mem_and_isMinOn t).2) z hz
  rw [contractedCompositeSecondOrderModel_apply, contractedCompositeSecondOrderModel_apply] at hmin_withTop
  rw [← coe_withTopRealPart hnext_dom, ← coe_withTopRealPart hz_dom] at hmin_withTop
  have hmin_real_coe :
      (((inner ℝ (∇ problem.smoothPart (method t)) (method (t + 1) - method t) +
              (1 / 2 : ℝ) *
                inner ℝ
                  (hessian problem.smoothPart (method t) (method (t + 1) - method t))
                  (method (t + 1) - method t) +
              withTopRealPart problem.nonsmoothPart (method (t + 1)) : ℝ) : WithTop ℝ)) ≤
        (((inner ℝ (∇ problem.smoothPart (method t)) (z - method t) +
              (1 / 2 : ℝ) *
                inner ℝ (hessian problem.smoothPart (method t) (z - method t)) (z - method t) +
              withTopRealPart problem.nonsmoothPart z : ℝ) : WithTop ℝ)) := by
    -- Read the minimizing-property inequality on the finite `ℝ` surface of the nonsmooth term.
    simpa [add_assoc, add_left_comm, add_comm] using hmin_withTop
  have hmin_real :
      inner ℝ (∇ problem.smoothPart (method t)) (method (t + 1) - method t) +
          (1 / 2 : ℝ) *
            inner ℝ
              (hessian problem.smoothPart (method t) (method (t + 1) - method t))
              (method (t + 1) - method t) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
        inner ℝ (∇ problem.smoothPart (method t)) (z - method t) +
          (1 / 2 : ℝ) *
            inner ℝ (hessian problem.smoothPart (method t) (z - method t)) (z - method t) +
          withTopRealPart problem.nonsmoothPart z := by
    exact_mod_cast hmin_real_coe
  -- Add back the frozen value `f(x_t)` to recover the full Taylor-model comparison.
  have hshifted := add_le_add_left hmin_real (problem.smoothPart (method t))
  simpa [secondOrderTaylorModelAt_apply, add_assoc, add_left_comm, add_comm] using hshifted

/-- Helper for Theorem 6.16: after using the minimizing property of the contracted quadratic
subproblem and the upper-model remainder at the actual successor, one obtains the weighted
successor inequality needed for the estimating-sequence induction. -/
private lemma weightedSecondOrderObjective_stepBound
    (method : CompositeTrustRegionContractionMethod problem x0)
    (a : ℕ → ℝ) {L Hν D : ℝ} (ν : Set.Icc (0 : ℝ) 1)
    (hHν_nonneg : 0 ≤ Hν)
    (ha_pos : ∀ t : ℕ, 0 < a t)
    (h_step : ∀ t : ℕ, method.stepSize t = τ[a](t))
    (hdiam :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet → ‖x - y‖ ≤ D)
    (h_hessian_bound : ∀ t : ℕ, ‖hessian problem.smoothPart (method t)‖ ≤ L)
    (h_upper_model :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet →
        problem.smoothPart y ≤
          secondOrderTaylorModelAt problem.smoothPart x y +
            Hν * Real.rpow ‖y - x‖ (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ))))
    (t : ℕ) {x : E} (hx : x ∈ problem.feasibleSet) :
    accumulatedWeights a (t + 1) *
        (problem.smoothPart (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1))) ≤
      accumulatedWeights a t *
          (problem.smoothPart (method t) +
            withTopRealPart problem.nonsmoothPart (method t)) +
        a (t + 1) *
          (problem.smoothPart (method t) +
            inner ℝ (∇ problem.smoothPart (method t)) (x - method t) +
            withTopRealPart problem.nonsmoothPart x) +
        secondOrderErrorIncrement a L Hν D ν t := by
  let τ := method.stepSize t
  let u :=
    problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)
  let w :=
    problem.smoothPart (method t) +
      inner ℝ (∇ problem.smoothPart (method t)) (x - method t) +
      withTopRealPart problem.nonsmoothPart x
  let z : E := (1 - τ) • method t + τ • x
  let holderCoeff : ℝ :=
    Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))
  have hA_pos : 0 < accumulatedWeights a (t + 1) :=
    accumulatedWeights_pos a ha_pos (t + 1)
  have hA_nonneg : 0 ≤ accumulatedWeights a (t + 1) := hA_pos.le
  have hτ_pos : 0 < τ := by
    simpa [τ] using (method.stepSize_mem_Ioc t).1
  have hτ_nonneg : 0 ≤ τ := hτ_pos.le
  have hτ_le_one : τ ≤ 1 := by
    simpa [τ] using (method.stepSize_mem_Ioc t).2
  have hD_nonneg : 0 ≤ D := by
    have hzero := hdiam (method.iterates_mem_feasibleSet t) (method.iterates_mem_feasibleSet t)
    simpa using hzero
  have hnorm_le :
      ‖method (t + 1) - method t‖ ≤ τ * D := by
    simpa [τ] using secondOrderSuccessorNormLeStepSizeMulDiameter method hdiam t
  have hpow_le :
      Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) ≤
        Real.rpow (τ * D) (2 + (ν : ℝ)) := by
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith [ν.2.1])
  have hpow_mul :
      Real.rpow (τ * D) (2 + (ν : ℝ)) =
        Real.rpow D (2 + (ν : ℝ)) * Real.rpow τ (2 + (ν : ℝ)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.mul_rpow hD_nonneg hτ_nonneg : Real.rpow (D * τ) (2 + (ν : ℝ)) =
        Real.rpow D (2 + (ν : ℝ)) * Real.rpow τ (2 + (ν : ℝ)))
  have hholder_remainder :
      Hν * Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) /
          ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) ≤
        holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
    -- Bound the Hölder remainder at the actual successor by the diameter-scaled power of `τ_t`.
    calc
      Hν * Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) /
          ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) ≤
        Hν * Real.rpow (τ * D) (2 + (ν : ℝ)) /
          ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
            have hdenom_pos : 0 < ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
              nlinarith [ν.2.1]
            have hcoeff_nonneg :
                0 ≤ Hν / ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
              exact div_nonneg hHν_nonneg hdenom_pos.le
            simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
              mul_le_mul_of_nonneg_left hpow_le hcoeff_nonneg
      _ = Hν * (Real.rpow D (2 + (ν : ℝ)) * Real.rpow τ (2 + (ν : ℝ))) /
            ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
            rw [hpow_mul]
      _ = holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
            dsimp [holderCoeff]
            ring
  have hz_contracted :
      z ∈ contractedFeasibleSet problem.feasibleSet (method t) τ := by
    -- The comparison point is exactly the contracted feasible interpolation toward `x`.
    exact mem_contractedFeasibleSet_iff.mpr ⟨x, hx, by simp [z]⟩
  have hmin_real :
      secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
        secondOrderTaylorModelAt problem.smoothPart (method t) z +
          withTopRealPart problem.nonsmoothPart z := by
    simpa [τ] using contractedCompositeModel_realMinBridge method t hz_contracted
  have hcontracted :
      secondOrderTaylorModelAt problem.smoothPart (method t) z +
          withTopRealPart problem.nonsmoothPart z ≤
        (1 - τ) * u + τ * w + (L / 2) * τ ^ (2 : ℕ) * D * D := by
    -- Rewrite the contracted comparison point on the affine-plus-quadratic surface.
    simpa [τ, z, u, w] using
      contractedSecondOrderModel_le_affineModel_addQuadraticError
        method hdiam h_hessian_bound t hx
  have hsucc_upper :
      problem.smoothPart (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
        secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) +
          holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
    -- Apply the given upper-model bound at the successor and then replace the displacement by
    -- the diameter-scaled `τ_t` bound.
    have hsmooth :=
      h_upper_model (method.iterates_mem_feasibleSet t) (method.iterates_mem_feasibleSet (t + 1))
    have hsmooth_shift :
        problem.smoothPart (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
          secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1)) +
            Hν * Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) /
              ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
      linarith
    have hholder_shift :
        secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1)) +
            Hν * Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) /
              ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) ≤
          secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1)) +
            holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
      linarith [hholder_remainder]
    exact hsmooth_shift.trans hholder_shift
  have hnormalized :
      problem.smoothPart (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
        (1 - τ) * u + τ * w +
          holderCoeff * Real.rpow τ (2 + (ν : ℝ)) +
          (L / 2) * τ ^ (2 : ℕ) * D * D := by
    -- Separate the minimizing-property bridge from the remainder bounds before rescaling.
    exact le_trans hsucc_upper (by linarith [hmin_real, hcontracted])
  have hscaled := mul_le_mul_of_nonneg_left hnormalized hA_nonneg
  have hτ_step : τ = τ[a](t) := by
    simpa [τ] using h_step t
  have hsplit :
      accumulatedWeights a (t + 1) *
          ((1 - τ[a](t)) * u + τ[a](t) * w +
            holderCoeff * Real.rpow (τ[a](t)) (2 + (ν : ℝ)) +
            (L / 2) * (τ[a](t)) ^ (2 : ℕ) * D * D) =
        accumulatedWeights a (t + 1) * ((1 - τ[a](t)) * u + τ[a](t) * w) +
          accumulatedWeights a (t + 1) *
            (holderCoeff * Real.rpow (τ[a](t)) (2 + (ν : ℝ))) +
          accumulatedWeights a (t + 1) *
            ((τ[a](t)) ^ (2 : ℕ) * ((L / 2) * D * D)) := by
    -- Split the single normalized successor bound into the affine, Hölder, and quadratic pieces
    -- consumed by the scalar rescaling lemmas.
    dsimp [holderCoeff]
    ring
  have hscaled_split :
      accumulatedWeights a (t + 1) *
          (problem.smoothPart (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1))) ≤
        accumulatedWeights a (t + 1) * ((1 - τ[a](t)) * u + τ[a](t) * w) +
          accumulatedWeights a (t + 1) *
            (holderCoeff * Real.rpow (τ[a](t)) (2 + (ν : ℝ))) +
          accumulatedWeights a (t + 1) *
            ((τ[a](t)) ^ (2 : ℕ) * ((L / 2) * D * D)) := by
    calc
      accumulatedWeights a (t + 1) *
          (problem.smoothPart (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1))) ≤
        accumulatedWeights a (t + 1) *
          ((1 - τ[a](t)) * u + τ[a](t) * w +
            holderCoeff * Real.rpow (τ[a](t)) (2 + (ν : ℝ)) +
            (L / 2) * (τ[a](t)) ^ (2 : ℕ) * D * D) := by
          simpa [hτ_step] using hscaled
      _ =
        accumulatedWeights a (t + 1) * ((1 - τ[a](t)) * u + τ[a](t) * w) +
          accumulatedWeights a (t + 1) *
            (holderCoeff * Real.rpow (τ[a](t)) (2 + (ν : ℝ))) +
          accumulatedWeights a (t + 1) *
            ((τ[a](t)) ^ (2 : ℕ) * ((L / 2) * D * D)) := hsplit
  have hholder_step :
      accumulatedWeights a (t + 1) *
          (holderCoeff * Real.rpow (τ[a](t)) (2 + (ν : ℝ))) ≤
        (a (t + 1) * a (t + 1) / accumulatedWeights a (t + 1)) * holderCoeff := by
    simpa [holderCoeff] using
      weightCoefficient_holder_rescaling a ha_pos Hν D ν hHν_nonneg hD_nonneg t
  have hafter_holder :
      accumulatedWeights a (t + 1) *
          (problem.smoothPart (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1))) ≤
        accumulatedWeights a (t + 1) * ((1 - τ[a](t)) * u + τ[a](t) * w) +
          (a (t + 1) * a (t + 1) / accumulatedWeights a (t + 1)) * holderCoeff +
          accumulatedWeights a (t + 1) *
            ((τ[a](t)) ^ (2 : ℕ) * ((L / 2) * D * D)) := by
    exact le_trans hscaled_split (by linarith [hholder_step])
  calc
    accumulatedWeights a (t + 1) *
        (problem.smoothPart (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1))) ≤
      accumulatedWeights a (t + 1) * ((1 - τ[a](t)) * u + τ[a](t) * w) +
        (a (t + 1) * a (t + 1) / accumulatedWeights a (t + 1)) * holderCoeff +
        accumulatedWeights a (t + 1) *
          ((τ[a](t)) ^ (2 : ℕ) * ((L / 2) * D * D)) := hafter_holder
    _ =
      accumulatedWeights a t *
          (problem.smoothPart (method t) +
            withTopRealPart problem.nonsmoothPart (method t)) +
        a (t + 1) *
          (problem.smoothPart (method t) +
            inner ℝ (∇ problem.smoothPart (method t)) (x - method t) +
            withTopRealPart problem.nonsmoothPart x) +
        (a (t + 1) * a (t + 1) / accumulatedWeights a (t + 1)) * holderCoeff +
        accumulatedWeights a (t + 1) *
          ((τ[a](t)) ^ (2 : ℕ) * ((L / 2) * D * D)) := by
            rw [successor_weighted_average_rescaling a ha_pos t u w]
    _ =
      accumulatedWeights a t *
          (problem.smoothPart (method t) +
            withTopRealPart problem.nonsmoothPart (method t)) +
        a (t + 1) *
          (problem.smoothPart (method t) +
            inner ℝ (∇ problem.smoothPart (method t)) (x - method t) +
            withTopRealPart problem.nonsmoothPart x) +
        secondOrderErrorIncrement a L Hν D ν t := by
            rw [weightCoefficient_square_rescaling a ha_pos L D t]
            simp [secondOrderErrorIncrement, secondOrderErrorIncrement_apply, holderCoeff,
              add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]

private lemma hessianQuadraticForm_nonnegAlongFeasibleDirection
    (method : CompositeTrustRegionContractionMethod problem x0)
    (t : ℕ) {y : E} (hy : y ∈ problem.feasibleSet) :
    0 ≤ inner ℝ (hessian problem.smoothPart (method t) (y - method t)) (y - method t) := by
  exact problem.smoothPart_convexC1.2.hessian_chord_nonneg
    (method.iterates_mem_feasibleSet t) hy

/-- Helper for Theorem 6.16: contracting toward a feasible comparison point scales the full
second-order composite gap by at least the step size `τ_t`. -/
private lemma contractedSecondOrderGapAlongSegment_ge_stepSizeMulGap
    (method : CompositeTrustRegionContractionMethod problem x0)
    (t : ℕ) {y : E} (hy : y ∈ problem.feasibleSet) :
    let τ := method.stepSize t
    let z : E := (1 - τ) • method t + τ • y
    (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
        (secondOrderTaylorModelAt problem.smoothPart (method t) z +
          withTopRealPart problem.nonsmoothPart z) ≥
      τ *
        ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
          (secondOrderTaylorModelAt problem.smoothPart (method t) y +
            withTopRealPart problem.nonsmoothPart y)) := by
  let τ := method.stepSize t
  let z : E := (1 - τ) • method t + τ • y
  let d : E := y - method t
  have hτ_nonneg : 0 ≤ τ := by
    simpa [τ] using (method.stepSize_mem_Ioc t).1.le
  have hτ_le_one : τ ≤ 1 := by
    simpa [τ] using (method.stepSize_mem_Ioc t).2
  have hτ_sq_le : τ ^ (2 : ℕ) ≤ τ := by
    nlinarith [hτ_nonneg, hτ_le_one]
  have h_one_sub_nonneg : 0 ≤ 1 - τ := sub_nonneg.mpr hτ_le_one
  have hsum_tau : 1 - τ + τ = 1 := by ring
  have hz_sub : z - method t = τ • d := by
    -- Normalize the contracted comparison point to the single feasible direction `d`.
    simp [z, d, sub_eq_add_neg, smul_add, add_smul, smul_sub, add_assoc, add_left_comm,
      add_comm]
  have hz_linear :
      inner ℝ (∇ problem.smoothPart (method t)) (z - method t) =
        τ * inner ℝ (∇ problem.smoothPart (method t)) d := by
    -- The linear Taylor term scales exactly with the contraction factor.
    rw [hz_sub, inner_smul_right]
  have hpsi :
      withTopRealPart problem.nonsmoothPart z ≤
        (1 - τ) * withTopRealPart problem.nonsmoothPart (method t) +
          τ * withTopRealPart problem.nonsmoothPart y := by
    -- Convexity controls the regularizer on the contracted segment point.
    simpa [z] using
      problem.nonsmoothPart_closedConvex.convexOn_withTopRealPart.2
        (method.iterates_mem_feasibleSet t) hy h_one_sub_nonneg hτ_nonneg hsum_tau
  have hquad_nonneg :
      0 ≤ inner ℝ (hessian problem.smoothPart (method t) d) d := by
    simpa [d] using
      hessianQuadraticForm_nonnegAlongFeasibleDirection method t hy
  have hquad_scale :
      (1 / 2 : ℝ) *
          inner ℝ (hessian problem.smoothPart (method t) (z - method t)) (z - method t) ≤
        τ * ((1 / 2 : ℝ) * inner ℝ (hessian problem.smoothPart (method t) d) d) := by
    have hscale :
        inner ℝ (hessian problem.smoothPart (method t) (z - method t)) (z - method t) =
          τ ^ (2 : ℕ) * inner ℝ (hessian problem.smoothPart (method t) d) d := by
      rw [hz_sub, map_smul, inner_smul_left, inner_smul_right]
      simpa [pow_two, mul_assoc]
    rw [hscale]
    nlinarith
  have hcontracted_model :
      secondOrderTaylorModelAt problem.smoothPart (method t) z +
          withTopRealPart problem.nonsmoothPart z ≤
        (1 - τ) *
            (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) +
          τ *
            (secondOrderTaylorModelAt problem.smoothPart (method t) y +
              withTopRealPart problem.nonsmoothPart y) := by
    have hpre :
        secondOrderTaylorModelAt problem.smoothPart (method t) z +
            withTopRealPart problem.nonsmoothPart z ≤
          problem.smoothPart (method t) +
            τ * inner ℝ (∇ problem.smoothPart (method t)) d +
            τ * ((1 / 2 : ℝ) * inner ℝ (hessian problem.smoothPart (method t) d) d) +
            ((1 - τ) * withTopRealPart problem.nonsmoothPart (method t) +
              τ * withTopRealPart problem.nonsmoothPart y) := by
      -- Expand the quadratic model once, then insert the Hessian and regularizer bounds.
      rw [secondOrderTaylorModelAt_apply, hz_linear]
      linarith
    calc
      secondOrderTaylorModelAt problem.smoothPart (method t) z +
          withTopRealPart problem.nonsmoothPart z ≤
        problem.smoothPart (method t) +
          τ * inner ℝ (∇ problem.smoothPart (method t)) d +
          τ * ((1 / 2 : ℝ) * inner ℝ (hessian problem.smoothPart (method t) d) d) +
          ((1 - τ) * withTopRealPart problem.nonsmoothPart (method t) +
            τ * withTopRealPart problem.nonsmoothPart y) := hpre
      _ =
        (1 - τ) *
            (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) +
          τ *
            (secondOrderTaylorModelAt problem.smoothPart (method t) y +
              withTopRealPart problem.nonsmoothPart y) := by
            rw [secondOrderTaylorModelAt_apply]
            dsimp [d]
            ring
  -- Rearrange the contracted-model comparison into the exact gap-scaling inequality.
  have hgap :
      (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
          (secondOrderTaylorModelAt problem.smoothPart (method t) z +
            withTopRealPart problem.nonsmoothPart z) ≥
        (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
          ((1 - τ) *
              (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) +
            τ *
              (secondOrderTaylorModelAt problem.smoothPart (method t) y +
                withTopRealPart problem.nonsmoothPart y)) := by
    linarith
  have hrewrite :
      (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
          ((1 - τ) *
              (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) +
            τ *
              (secondOrderTaylorModelAt problem.smoothPart (method t) y +
                withTopRealPart problem.nonsmoothPart y)) =
        τ *
          ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (secondOrderTaylorModelAt problem.smoothPart (method t) y +
              withTopRealPart problem.nonsmoothPart y)) := by
    ring
  rw [hrewrite] at hgap
  simpa [τ, z] using hgap

/-- Helper for Theorem 6.16: every feasible comparison point yields a real one-step drop bound
against its second-order composite gap, up to the Hölder remainder. -/
private lemma objectiveDrop_ge_stepSizeMulSecondOrderGap_subHolderError
    (method : CompositeTrustRegionContractionMethod problem x0)
    {Hν D : ℝ} (ν : Set.Icc (0 : ℝ) 1)
    (hHν_nonneg : 0 ≤ Hν)
    (hdiam :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet → ‖x - y‖ ≤ D)
    (h_upper_model :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet →
        problem.smoothPart y ≤
          secondOrderTaylorModelAt problem.smoothPart x y +
            Hν * Real.rpow ‖y - x‖ (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ))))
    (t : ℕ) {y : E} (hy : y ∈ problem.feasibleSet) :
    ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
          (problem.smoothPart (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1))) : ℝ) ≥
      method.stepSize t *
          ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (secondOrderTaylorModelAt problem.smoothPart (method t) y +
              withTopRealPart problem.nonsmoothPart y)) -
        ((Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) *
          Real.rpow (method.stepSize t) (2 + (ν : ℝ))) := by
  let τ := method.stepSize t
  let z : E := (1 - τ) • method t + τ • y
  let holderCoeff : ℝ :=
    Hν * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))
  have hτ_pos : 0 < τ := by
    simpa [τ] using (method.stepSize_mem_Ioc t).1
  have hτ_nonneg : 0 ≤ τ := hτ_pos.le
  have hD_nonneg : 0 ≤ D := by
    have hzero := hdiam (method.iterates_mem_feasibleSet t) (method.iterates_mem_feasibleSet t)
    simpa using hzero
  have hnorm_le :
      ‖method (t + 1) - method t‖ ≤ τ * D := by
    simpa [τ] using secondOrderSuccessorNormLeStepSizeMulDiameter method hdiam t
  have hpow_le :
      Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) ≤
        Real.rpow (τ * D) (2 + (ν : ℝ)) := by
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith [ν.2.1])
  have hpow_mul :
      Real.rpow (τ * D) (2 + (ν : ℝ)) =
        Real.rpow D (2 + (ν : ℝ)) * Real.rpow τ (2 + (ν : ℝ)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.mul_rpow hD_nonneg hτ_nonneg : Real.rpow (D * τ) (2 + (ν : ℝ)) =
        Real.rpow D (2 + (ν : ℝ)) * Real.rpow τ (2 + (ν : ℝ)))
  have hholder_remainder :
      Hν * Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) /
          ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) ≤
        holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
    -- Bound the successor-model remainder by the diameter-scaled power of the step size.
    calc
      Hν * Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) /
          ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) ≤
        Hν * Real.rpow (τ * D) (2 + (ν : ℝ)) /
          ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
            have hdenom_pos : 0 < ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
              nlinarith [ν.2.1]
            have hcoeff_nonneg :
                0 ≤ Hν / ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
              exact div_nonneg hHν_nonneg hdenom_pos.le
            simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
              mul_le_mul_of_nonneg_left hpow_le hcoeff_nonneg
      _ = Hν * (Real.rpow D (2 + (ν : ℝ)) * Real.rpow τ (2 + (ν : ℝ))) /
            ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
            rw [hpow_mul]
      _ = holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
            dsimp [holderCoeff]
            ring
  have hz_contracted :
      z ∈ contractedFeasibleSet problem.feasibleSet (method t) τ := by
    -- The feasible comparison point `y` induces the contracted witness used by the subproblem.
    exact mem_contractedFeasibleSet_iff.mpr ⟨y, hy, by simp [z]⟩
  have hmin_real :
      secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
        secondOrderTaylorModelAt problem.smoothPart (method t) z +
          withTopRealPart problem.nonsmoothPart z := by
    simpa [τ] using contractedCompositeModel_realMinBridge method t hz_contracted
  have hsucc_upper :
      problem.smoothPart (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
        secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) +
          holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
    have hsmooth :=
      h_upper_model (method.iterates_mem_feasibleSet t) (method.iterates_mem_feasibleSet (t + 1))
    have hsmooth_shift :
        problem.smoothPart (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
          secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1)) +
            Hν * Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) /
              ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) := by
      -- Add the nonsmooth term to the upper-model comparison at the actual successor.
      linarith
    have hholder_shift :
        secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1)) +
            Hν * Real.rpow ‖method (t + 1) - method t‖ (2 + (ν : ℝ)) /
              ((1 + (ν : ℝ)) * (2 + (ν : ℝ))) ≤
          secondOrderTaylorModelAt problem.smoothPart (method t) (method (t + 1)) +
            withTopRealPart problem.nonsmoothPart (method (t + 1)) +
            holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
      linarith [hholder_remainder]
    exact hsmooth_shift.trans hholder_shift
  have hcontracted_gap :
      (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
          (secondOrderTaylorModelAt problem.smoothPart (method t) z +
            withTopRealPart problem.nonsmoothPart z) ≥
        τ *
          ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (secondOrderTaylorModelAt problem.smoothPart (method t) y +
              withTopRealPart problem.nonsmoothPart y)) := by
    simpa [τ, z] using
      contractedSecondOrderGapAlongSegment_ge_stepSizeMulGap method t hy
  -- Combine the upper-model comparison at the successor with the contracted-gap scaling.
  have hsucc_contracted :
      problem.smoothPart (method (t + 1)) +
          withTopRealPart problem.nonsmoothPart (method (t + 1)) ≤
        secondOrderTaylorModelAt problem.smoothPart (method t) z +
          withTopRealPart problem.nonsmoothPart z +
          holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
    linarith [hsucc_upper, hmin_real]
  have hdrop_lower :
      ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (problem.smoothPart (method (t + 1)) +
              withTopRealPart problem.nonsmoothPart (method (t + 1))) : ℝ) ≥
        ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (secondOrderTaylorModelAt problem.smoothPart (method t) z +
              withTopRealPart problem.nonsmoothPart z +
              holderCoeff * Real.rpow τ (2 + (ν : ℝ))) : ℝ) := by
    linarith
  have hcontracted_err :
      ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (secondOrderTaylorModelAt problem.smoothPart (method t) z +
              withTopRealPart problem.nonsmoothPart z +
              holderCoeff * Real.rpow τ (2 + (ν : ℝ))) : ℝ) ≥
        τ *
            ((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
              (secondOrderTaylorModelAt problem.smoothPart (method t) y +
                withTopRealPart problem.nonsmoothPart y)) -
          holderCoeff * Real.rpow τ (2 + (ν : ℝ)) := by
    linarith [hcontracted_gap]
  dsimp [τ, z, holderCoeff] at hdrop_lower hcontracted_err ⊢
  exact le_trans hcontracted_err hdrop_lower

-- Proof sketch: combine the local quadratic-model minimizing property from
-- `CompositeTrustRegionContractionMethod.iterates_succ_mem_and_isMinOn` with the update formula
-- `x_{t+1} = (1 - τ_t) x_t + τ_t v_t`, use the quadratic upper-model assumption with Hölder
-- remainder and the operator-norm bound on the canonical Hessian to control the estimating-
-- sequence error, and then rewrite the second displayed inequality through the source-facing
-- second-order optimality measure on `Q ∩ dom Ψ`.
/-- Equation `(6.4.55)` in Theorem 6.16: for every `ν ∈ [0, 1]`, the estimating-sequence bound
`A_t \bar f(x_t) ≤ φ_t(x) + \hat C_{ν,t}` holds for all `t ≥ 0` and `x ∈ Q`. -/
theorem estimating_function_bound
    (method : CompositeTrustRegionContractionMethod problem x0)
    (a : ℕ → ℝ) {L D : ℝ} (Hν : NNReal) (xStar : E)
    (ν : Set.Icc (0 : ℝ) 1)
    (hxStar :
      xStar ∈
        argmin[problem.feasibleSet]
          (fun x ↦ problem.smoothPart x + withTopRealPart problem.nonsmoothPart x))
    (ha_pos : ∀ t : ℕ, 0 < a t)
    (h_step : ∀ t : ℕ, method.stepSize t = τ[a](t))
    (hdiam :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet → ‖x - y‖ ≤ D)
    (h_hessian_bound : ∀ t : ℕ, ‖hessian problem.smoothPart (method t)‖ ≤ L)
    (h_upper_model :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet →
        problem.smoothPart y ≤
          secondOrderTaylorModelAt problem.smoothPart x y +
            (Hν : ℝ) * Real.rpow ‖y - x‖ (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) :
    ∀ t : ℕ, ∀ x : E, x ∈ problem.feasibleSet →
      A[a](t) *
          (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) ≤
        estimatingFunction method a t x + errorTerm method a xStar L (Hν : ℝ) D ν t := by
  rcases mem_constrainedArgmin_iff.mp hxStar with ⟨_, hxStar_min⟩
  intro t
  induction t with
  | zero =>
      intro x hx
      have ha0_nonneg : 0 ≤ a 0 := (ha_pos 0).le
      have hxStar_le :
          problem.smoothPart xStar + withTopRealPart problem.nonsmoothPart xStar ≤
            problem.smoothPart x + withTopRealPart problem.nonsmoothPart x := by
        exact (isMinOn_iff.mp hxStar_min) x hx
      have hbase_gap :
          problem.smoothPart (method 0) + withTopRealPart problem.nonsmoothPart (method 0) ≤
            problem.smoothPart x + withTopRealPart problem.nonsmoothPart x +
              ((problem.smoothPart (method 0) + withTopRealPart problem.nonsmoothPart (method 0)) -
                (problem.smoothPart xStar + withTopRealPart problem.nonsmoothPart xStar)) := by
        linarith
      have hbase_scaled := mul_le_mul_of_nonneg_left hbase_gap ha0_nonneg
      -- The initial stage uses only the minimizing property of `xStar` and the explicit initial
      -- error term.
      calc
        A[a](0) *
            (problem.smoothPart (method 0) +
              withTopRealPart problem.nonsmoothPart (method 0)) ≤
          a 0 *
            (problem.smoothPart x + withTopRealPart problem.nonsmoothPart x +
              ((problem.smoothPart (method 0) + withTopRealPart problem.nonsmoothPart (method 0)) -
                (problem.smoothPart xStar + withTopRealPart problem.nonsmoothPart xStar))) := by
              simpa [accumulatedWeights_apply] using hbase_scaled
        _ =
          estimatingFunction method a 0 x + errorTerm method a xStar L (Hν : ℝ) D ν 0 := by
              rw [estimatingFunction_zero, errorTerm_def, secondOrderError_zero]
              ring
  | succ t ih =>
      intro x hx
      let stepTerm :=
        a (t + 1) *
          (problem.smoothPart (method t) +
            inner ℝ (∇ problem.smoothPart (method t)) (x - method t) +
            withTopRealPart problem.nonsmoothPart x)
      let inc := secondOrderErrorIncrement a L (Hν : ℝ) D ν t
      have hstep :=
        weightedSecondOrderObjective_stepBound method a ν Hν.2 ha_pos h_step hdiam
          h_hessian_bound h_upper_model t hx
      have hcombine :
          accumulatedWeights a t *
              (problem.smoothPart (method t) +
                withTopRealPart problem.nonsmoothPart (method t)) +
            stepTerm + inc ≤
          estimatingFunction method a t x + errorTerm method a xStar L (Hν : ℝ) D ν t +
            stepTerm + inc := by
        have hih_step_raw :
            accumulatedWeights a t *
                (problem.smoothPart (method t) +
                  withTopRealPart problem.nonsmoothPart (method t)) + stepTerm ≤
              estimatingFunction method a t x + errorTerm method a xStar L (Hν : ℝ) D ν t +
                stepTerm := by
          simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right (ih x hx) stepTerm
        have hcombine_raw :
            inc +
                (accumulatedWeights a t *
                    (problem.smoothPart (method t) +
                      withTopRealPart problem.nonsmoothPart (method t)) + stepTerm) ≤
              inc +
                (estimatingFunction method a t x + errorTerm method a xStar L (Hν : ℝ) D ν t +
                  stepTerm) := by
          exact add_le_add_right hih_step_raw inc
        -- Add the same scalar increment to both sides after the induction step.
        simpa [add_assoc, add_left_comm, add_comm] using hcombine_raw
      have hstep' :
          accumulatedWeights a (t + 1) *
              (problem.smoothPart (method (t + 1)) +
                withTopRealPart problem.nonsmoothPart (method (t + 1))) ≤
            accumulatedWeights a t *
                (problem.smoothPart (method t) +
                  withTopRealPart problem.nonsmoothPart (method t)) +
              stepTerm + inc := by
        simpa [stepTerm, inc] using hstep
      have hfinal :
          accumulatedWeights a (t + 1) *
              (problem.smoothPart (method (t + 1)) +
                withTopRealPart problem.nonsmoothPart (method (t + 1))) ≤
            estimatingFunction method a t x + errorTerm method a xStar L (Hν : ℝ) D ν t +
              stepTerm + inc := by
        exact le_trans hstep' hcombine
      -- The successor step is the one-step weighted bound followed by one unfolding of the two
      -- recursive owner surfaces.
      simpa [estimatingFunction_succ, errorTerm_def, secondOrderError_succ, stepTerm, inc,
        add_assoc, add_left_comm, add_comm] using hfinal

/-- Equation `(6.4.56)` in Theorem 6.16: for every `t ≥ 0`, the one-step decrease satisfies the
canonical `EReal`-valued objective-drop inequality, keeping the internal owner
`secondOrderOptimalityMeasure` on its native value layer. -/
theorem objective_drop_lower_bound
    (method : CompositeTrustRegionContractionMethod problem x0)
    {D : ℝ} (Hν : NNReal)
    (ν : Set.Icc (0 : ℝ) 1)
    (hdiam :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet → ‖x - y‖ ≤ D)
    (h_upper_model :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet →
        problem.smoothPart y ≤
          secondOrderTaylorModelAt problem.smoothPart x y +
            (Hν : ℝ) * Real.rpow ‖y - x‖ (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) :
    ∀ t : ℕ,
      (((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (problem.smoothPart (method (t + 1)) +
              withTopRealPart problem.nonsmoothPart (method (t + 1))) : ℝ) : EReal) ≥
        (method.stepSize t : EReal) *
            θ[problem.feasibleSet, problem.smoothPart, problem.nonsmoothPart](
              ⟨method t, iterate_mem_optimalityDomain method t⟩) -
          ((((Hν : ℝ) * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) *
            Real.rpow (method.stepSize t) (2 + (ν : ℝ)) : ℝ) : EReal) := by
  intro t
  let drop : ℝ :=
    (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
      (problem.smoothPart (method (t + 1)) +
        withTopRealPart problem.nonsmoothPart (method (t + 1)))
  let err : ℝ :=
    (((Hν : ℝ) * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) *
      Real.rpow (method.stepSize t) (2 + (ν : ℝ)))
  have hτ_pos : 0 < method.stepSize t := (method.stepSize_mem_Ioc t).1
  have hτE_pos : 0 < (method.stepSize t : EReal) := by
    exact_mod_cast hτ_pos
  have hτE_top : (method.stepSize t : EReal) ≠ ⊤ := by
    simp
  have hgap_div :
      θ[problem.feasibleSet, problem.smoothPart, problem.nonsmoothPart](
          ⟨method t, iterate_mem_optimalityDomain method t⟩) ≤
        ((((drop + err) / method.stepSize t : ℝ) : EReal)) := by
    -- Package the pointwise real drop estimate into a uniform `EReal` upper bound on `θ(x_t)`.
    refine secondOrderOptimalityMeasure_le_of_realBound (method := method) t ?_
    intro y hy
    have hy_drop :=
      objectiveDrop_ge_stepSizeMulSecondOrderGap_subHolderError
        method ν Hν.2 hdiam h_upper_model t hy
    dsimp [drop, err] at hy_drop ⊢
    exact (le_div_iff₀ hτ_pos).2 (by linarith)
  have hmul :
      θ[problem.feasibleSet, problem.smoothPart, problem.nonsmoothPart](
          ⟨method t, iterate_mem_optimalityDomain method t⟩) *
          (method.stepSize t : EReal) ≤
        (drop : EReal) + (err : EReal) := by
    -- Move from the divided bound to the scaled gap bound using positivity of the step size.
    have hgap_div' :
        θ[problem.feasibleSet, problem.smoothPart, problem.nonsmoothPart](
            ⟨method t, iterate_mem_optimalityDomain method t⟩) ≤
          ((drop : EReal) + (err : EReal)) / (method.stepSize t : EReal) := by
      simpa [EReal.coe_div, EReal.coe_add] using hgap_div
    exact (EReal.le_div_iff_mul_le hτE_pos hτE_top).1 hgap_div'
  have hsub :
      (method.stepSize t : EReal) *
            θ[problem.feasibleSet, problem.smoothPart, problem.nonsmoothPart](
              ⟨method t, iterate_mem_optimalityDomain method t⟩) -
          (err : EReal) ≤
        (drop : EReal) := by
    -- Rearrange the scaled gap estimate into the textbook lower-bound form.
    exact EReal.sub_le_of_le_add (by simpa [add_comm, mul_comm] using hmul)
  simpa [drop, err, mul_comm] using hsub

-- Source-facing split: expose `(6.4.55)` and `(6.4.56)` separately, and package them together in
-- the full textbook theorem.
/-- Theorem 6.16: if `{x_t}` is generated by method `(6.4.50)`, then for every `ν ∈ [0, 1]`,
every integer `t ≥ 0`, and every `x ∈ Q`, the estimating-sequence bound `(6.4.55)` holds;
moreover, for every integer `t ≥ 0`, the objective-drop inequality `(6.4.56)` holds. -/
theorem estimating_function_bound_and_objective_drop
    (method : CompositeTrustRegionContractionMethod problem x0)
    (a : ℕ → ℝ) {L D : ℝ} (Hν : NNReal) (xStar : E)
    (ν : Set.Icc (0 : ℝ) 1)
    (hxStar :
      xStar ∈
        argmin[problem.feasibleSet]
          (fun x ↦ problem.smoothPart x + withTopRealPart problem.nonsmoothPart x))
    (ha_pos : ∀ t : ℕ, 0 < a t)
    (h_step : ∀ t : ℕ, method.stepSize t = τ[a](t))
    (hdiam :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet → ‖x - y‖ ≤ D)
    (h_hessian_bound : ∀ t : ℕ, ‖hessian problem.smoothPart (method t)‖ ≤ L)
    (h_upper_model :
      ∀ ⦃x y : E⦄, x ∈ problem.feasibleSet → y ∈ problem.feasibleSet →
        problem.smoothPart y ≤
          secondOrderTaylorModelAt problem.smoothPart x y +
            (Hν : ℝ) * Real.rpow ‖y - x‖ (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) :
    (∀ t : ℕ, ∀ x : E, x ∈ problem.feasibleSet →
      A[a](t) *
          (problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) ≤
        estimatingFunction method a t x + errorTerm method a xStar L (Hν : ℝ) D ν t) ∧
    (∀ t : ℕ,
      (((problem.smoothPart (method t) + withTopRealPart problem.nonsmoothPart (method t)) -
            (problem.smoothPart (method (t + 1)) +
              withTopRealPart problem.nonsmoothPart (method (t + 1))) : ℝ) : EReal) ≥
        (method.stepSize t : EReal) *
            θ[problem.feasibleSet, problem.smoothPart, problem.nonsmoothPart](
              ⟨method t, iterate_mem_optimalityDomain method t⟩) -
          ((((Hν : ℝ) * Real.rpow D (2 + (ν : ℝ)) / ((1 + (ν : ℝ)) * (2 + (ν : ℝ)))) *
            Real.rpow (method.stepSize t) (2 + (ν : ℝ)) : ℝ) : EReal)) := by
  constructor
  · -- The first displayed inequality is exactly the already-proved estimating-sequence bound.
    exact estimating_function_bound method a Hν xStar ν hxStar ha_pos h_step hdiam
      h_hessian_bound h_upper_model
  · -- The second displayed inequality is the `EReal` objective-drop theorem just proved above.
    exact objective_drop_lower_bound method Hν ν hdiam h_upper_model

end Method

end SecondOrderLocalModel

end
