/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_8_extra_4
import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_13
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_8_2
import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_1_8

noncomputable section

open Filter
open scoped GeneralizedJacobian

section Chapter14Theorem1483

variable {n : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev JacobianMap (n : ℕ) := Point n →L[ℝ] Point n

/-- The local hypotheses for semismooth Newton at the source solution `xStar`: `F xStar = 0`,
`F` is semismooth at `xStar`, and every element of the canonical generalized Jacobian
`(∂ F) xStar = ∂F(xStar)` is invertible. -/
structure HasSemismoothNewtonLocalConvergenceAssumptions
    (F : Point n → Point n) (xStar : Point n) : Prop where
  map_eq_zero : F xStar = 0
  semismoothAt : SemismoothAt F xStar
  jacobian_isInvertible {V : JacobianMap n} (_ : V ∈ (∂ F) xStar) : V.IsInvertible

/-- A radius `r` is a semismooth Newton well-defined neighborhood of `xStar` when every point of
`Metric.closedBall xStar r` admits at least one generalized-Jacobian choice, every allowed choice
there is invertible, and every corresponding semismooth Newton step `(14.8.18)` stays in that
closed ball. Hence admissible semismooth Newton selections exist and remain admissible in the
neighborhood. -/
structure SemismoothNewtonWellDefinedOnClosedBall
    (F : Point n → Point n) (xStar : Point n) (r : ℝ) : Prop where
  /-- Every point of `Metric.closedBall xStar r` admits at least one generalized-Jacobian choice,
  so the local semismooth Newton method has an admissible operator to select there. -/
  selectedOperator_nonempty {x : Point n} (_ : x ∈ Metric.closedBall xStar r) :
    ((∂ F) x).Nonempty
  /-- Every allowed generalized-Jacobian element on `Metric.closedBall xStar r` is invertible,
  so the source Newton step is genuinely defined for arbitrary selections there. -/
  selectedOperator_isInvertible {x : Point n} (_ : x ∈ Metric.closedBall xStar r)
      {V : JacobianMap n} (_ : V ∈ (∂ F) x) : V.IsInvertible
  /-- Every semismooth Newton step produced by an allowed generalized-Jacobian choice at a point
  of `Metric.closedBall xStar r` stays in that closed ball. -/
  step_mem_closedBall {x : Point n} (hx : x ∈ Metric.closedBall xStar r)
      {V : JacobianMap n} (hV : V ∈ (∂ F) x) :
      generalizedNewtonStep F x V (selectedOperator_isInvertible hx hV) ∈
        Metric.closedBall xStar r

/-- A closed ball centered at `xStar` is a semismooth Newton well-defined neighborhood exactly
when every point in the ball admits an allowed generalized-Jacobian choice, every such choice is
invertible, and every corresponding semismooth Newton step stays in the ball. -/
theorem semismoothNewtonWellDefinedOnClosedBall_iff
    (F : Point n → Point n) (xStar : Point n) (r : ℝ) :
    SemismoothNewtonWellDefinedOnClosedBall F xStar r ↔
      (∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ((∂ F) x).Nonempty) ∧
      (∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : JacobianMap n⦄, V ∈ (∂ F) x → V.IsInvertible) ∧
      (∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : JacobianMap n⦄, (hV : V ∈ (∂ F) x) → (hVInv : V.IsInvertible) →
          generalizedNewtonStep F x V hVInv ∈
            Metric.closedBall xStar r) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact h.selectedOperator_nonempty hx
    · intro x hx V hV
      exact h.selectedOperator_isInvertible hx hV
    · intro x hx V hV hVInv
      simpa using h.step_mem_closedBall hx hV
  · rintro ⟨hNonempty, hInvertible, hStep⟩
    refine
      { selectedOperator_nonempty := ?_
        selectedOperator_isInvertible := ?_
        step_mem_closedBall := ?_ }
    · intro x hx
      exact hNonempty hx
    · intro x hx V hV
      exact hInvertible hx hV
    · intro x hx V hV
      have hVInv : V.IsInvertible := hInvertible hx hV
      simpa using hStep hx hV hVInv

/-- `SemismoothNewtonConvergesOnClosedBall F xStar r` means that the
semismooth Newton method `(14.8.18)` is well-defined on `Metric.closedBall xStar r` and every
semismooth Newton method for `F` whose initial point lies there converges to `xStar`. -/
class SemismoothNewtonConvergesOnClosedBall
    (F : Point n → Point n) (xStar : Point n) (r : ℝ) : Prop where
  /-- The semismooth Newton method is well-defined on `Metric.closedBall xStar r`. -/
  wellDefined :
    SemismoothNewtonWellDefinedOnClosedBall F xStar r
  /-- Every semismooth Newton method for `F` started in `Metric.closedBall xStar r` converges
  to `xStar`. -/
  tendsto_of_method (method : NonsmoothNewtonMethod n)
      (_ : method.map = F)
      (_ : method.initialPoint ∈ Metric.closedBall xStar r) :
      Tendsto method.iterate atTop (nhds xStar)

/-- `SemismoothNewtonConvergesOnClosedBall F xStar r` holds exactly when
the semismooth Newton method `(14.8.18)` is well-defined on `Metric.closedBall xStar r` and
every semismooth Newton method for `F` whose initial point lies there converges to `xStar`. -/
theorem semismoothNewtonConvergesOnClosedBall_iff
    (F : Point n → Point n) (xStar : Point n) (r : ℝ) :
    SemismoothNewtonConvergesOnClosedBall F xStar r ↔
      SemismoothNewtonWellDefinedOnClosedBall F xStar r ∧
      (∀ method : NonsmoothNewtonMethod n,
        method.map = F →
        method.initialPoint ∈ Metric.closedBall xStar r →
          Tendsto method.iterate atTop (nhds xStar)) := by
  constructor
  · intro h
    exact ⟨h.wellDefined, h.tendsto_of_method⟩
  · rintro ⟨hWellDefined, hTendsto⟩
    exact
      { wellDefined := hWellDefined
        tendsto_of_method := hTendsto }

/-- Helper for Chapter14 Theorem 14.8.3: Lemma 14.8.2 can be shrunk once from its open-ball
inverse-control neighborhood to a closed-ball neighborhood with the same generalized-Jacobian
nonemptiness, invertibility, and inverse-norm bound. -/
lemma existsInverseControlClosedBall
    (F : Point n → Point n) (xStar : Point n)
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar) :
    ∃ r > 0, ∃ β : ℝ, 0 ≤ β ∧
      ∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ((∂ F) x).Nonempty ∧
          ∀ ⦃V : JacobianMap n⦄, V ∈ (∂ F) x →
            V.IsInvertible ∧ ‖V.inverse‖ ≤ β := by
  have hLocal : LocallyLipschitzAt F xStar := h_assumptions.semismoothAt.toLocallyLipschitzAt
  rcases exists_ball_bound_of_generalizedJacobian_nonsingularAt
      F xStar hLocal (fun _ hV ↦ h_assumptions.jacobian_isInvertible hV) with
    ⟨ρ, hρ_pos, β, hBall⟩
  have hxStar_ball : xStar ∈ Metric.ball xStar ρ := by
    simpa [Metric.mem_ball] using hρ_pos
  have hβ_nonneg : 0 ≤ β := by
    rcases (hBall hxStar_ball).1 with ⟨V, hV⟩
    exact le_trans (norm_nonneg _) ((hBall hxStar_ball).2 hV).2
  refine ⟨ρ / 2, by linarith, β, hβ_nonneg, ?_⟩
  intro x hx
  have hx_ball : x ∈ Metric.ball xStar ρ := by
    refine Metric.mem_ball.2 ?_
    calc
      dist x xStar ≤ ρ / 2 := by
        simpa [Metric.mem_closedBall] using hx
      _ < ρ := by linarith
  exact hBall hx_ball

/-- Helper for Chapter14 Theorem 14.8.3: the one-sided directional derivative is positively
homogeneous in the direction variable. This is the fixed-ray transport needed when the Newton
proof rewrites `x - xStar` as `‖x - xStar‖ • u` with `u` on the unit sphere. -/
lemma oneSidedDirectionalDeriv_smul_pos
    {F : Point n → Point n} {xStar h : Point n} {t : ℝ}
    (ht : 0 < t)
    (h_dir :
      HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F xStar h) xStar h) :
    oneSidedDirectionalDeriv F xStar (t • h) =
      t • oneSidedDirectionalDeriv F xStar h := by
  have h_dir' :
      HasDerivWithinAt
        (fun s : ℝ ↦ F (xStar + s • h))
        (oneSidedDirectionalDeriv F xStar h)
        (Set.Ici 0) 0 := by
    simpa [HasOneSidedDirectionalDerivAt] using h_dir
  have h_mul0 : HasDerivAt (fun s : ℝ ↦ t * s) (t * 1) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul t)
  have h_mul : HasDerivWithinAt (fun s : ℝ ↦ t * s) t (Set.Ici 0) 0 := by
    simpa using h_mul0.hasDerivWithinAt
  have h_comp :
      HasDerivWithinAt
        ((fun s : ℝ ↦ F (xStar + s • h)) ∘ fun s : ℝ ↦ t * s)
        (t • oneSidedDirectionalDeriv F xStar h)
        (Set.Ici 0) 0 := by
    exact
      h_dir'.scomp_of_eq 0 h_mul
        (by
          intro s hs
          exact mul_nonneg ht.le hs)
        (by ring)
  have hfun :
      (fun s : ℝ ↦ F (xStar + (t * s) • h)) =
        ((fun s : ℝ ↦ F (xStar + s • h)) ∘ fun s : ℝ ↦ t * s) := by
    funext s
    rfl
  have h_comp' :
      HasDerivWithinAt
        (fun s : ℝ ↦ F (xStar + (t * s) • h))
        (t • oneSidedDirectionalDeriv F xStar h)
        (Set.Ici 0) 0 := by
    simpa [hfun] using h_comp
  have h_scaled :
      HasOneSidedDirectionalDerivAt
        F (t • oneSidedDirectionalDeriv F xStar h) xStar (t • h) := by
    simpa [HasOneSidedDirectionalDerivAt, smul_smul, mul_assoc, mul_left_comm, mul_comm] using
      h_comp'
  exact HasOneSidedDirectionalDerivAt.oneSidedDirectionalDeriv_eq h_scaled

/-- Helper for Chapter14 Theorem 14.8.3: away from the base point, the secant defect along a
nonzero step `h` factors as the step length `‖h‖` times the normalized quotient defect on the
unit-scale direction `(‖h‖)⁻¹ • h`. This isolates the remaining rate blocker at the quotient
level, where an order-`p` estimate would immediately yield the desired order-`1 + p` secant
bound. -/
lemma secantDefect_eq_norm_smul_differenceQuotient
    {F : Point n → Point n} {xStar h : Point n}
    (hh : h ≠ 0)
    (h_dir :
      HasOneSidedDirectionalDerivAt F
        (oneSidedDirectionalDeriv F xStar ((‖h‖)⁻¹ • h))
        xStar ((‖h‖)⁻¹ • h)) :
    F (xStar + h) - F xStar - oneSidedDirectionalDeriv F xStar h =
      ‖h‖ •
        (semismoothDifferenceQuotient F xStar (((‖h‖)⁻¹ • h), ‖h‖) -
          oneSidedDirectionalDeriv F xStar ((‖h‖)⁻¹ • h)) := by
  let u : Point n := (‖h‖)⁻¹ • h
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hnorm_ne : ‖h‖ ≠ 0 := hnorm_pos.ne'
  have hdecomp : ‖h‖ • u = h := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
  have hderiv :
      oneSidedDirectionalDeriv F xStar h =
        ‖h‖ • oneSidedDirectionalDeriv F xStar u := by
    simpa [u, hdecomp] using
      oneSidedDirectionalDeriv_smul_pos
        hnorm_pos h_dir
  have hsecant :
      ‖h‖ • semismoothDifferenceQuotient F xStar (u, ‖h‖) =
        F (xStar + h) - F xStar := by
    calc
      ‖h‖ • semismoothDifferenceQuotient F xStar (u, ‖h‖)
          = ‖h‖ • ((1 / ‖h‖ : ℝ) • (F (xStar + ‖h‖ • u) - F xStar)) := by
              rw [semismoothDifferenceQuotient_apply]
      _ = F (xStar + ‖h‖ • u) - F xStar := by
            rw [smul_smul, one_div, mul_inv_cancel₀ hnorm_ne, one_smul]
      _ = F (xStar + h) - F xStar := by rw [hdecomp]
  calc
    F (xStar + h) - F xStar - oneSidedDirectionalDeriv F xStar h
        = F (xStar + ‖h‖ • u) - F xStar - ‖h‖ • oneSidedDirectionalDeriv F xStar u := by
            rw [hdecomp, hderiv]
    _ = ‖h‖ • semismoothDifferenceQuotient F xStar (u, ‖h‖) -
          ‖h‖ • oneSidedDirectionalDeriv F xStar u := by
          rw [hdecomp, ← hsecant]
    _ = ‖h‖ •
          (semismoothDifferenceQuotient F xStar (u, ‖h‖) -
            oneSidedDirectionalDeriv F xStar u) := by
          rw [smul_sub]

/-- Helper for Chapter14 Theorem 14.8.3: a uniform contraction estimate for every admissible
Newton step on `Metric.closedBall xStar r` packages directly into the closed-ball well-definedness
owner. -/
lemma semismoothNewtonWellDefinedOnClosedBall_of_stepContraction
    (F : Point n → Point n) (xStar : Point n) (r q : ℝ)
    (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1)
    (hNonempty :
      ∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r → ((∂ F) x).Nonempty)
    (hInvertible :
      ∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : JacobianMap n⦄, V ∈ (∂ F) x → V.IsInvertible)
    (hStepContraction :
      ∀ ⦃x : Point n⦄, (hx : x ∈ Metric.closedBall xStar r) →
        ∀ ⦃V : JacobianMap n⦄, (hV : V ∈ (∂ F) x) →
          ‖generalizedNewtonStep F x V (hInvertible hx hV) - xStar‖ ≤
            q * ‖x - xStar‖) :
    SemismoothNewtonWellDefinedOnClosedBall F xStar r := by
  refine
    { selectedOperator_nonempty := fun {x} hx ↦ hNonempty hx
      selectedOperator_isInvertible := fun {x} hx {V} hV ↦ hInvertible hx hV
      step_mem_closedBall := ?_ }
  intro x hx V hV
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖generalizedNewtonStep F x V (hInvertible hx hV) - xStar‖ ≤ q * ‖x - xStar‖ :=
      hStepContraction hx hV
    _ ≤ q * r := by
      have hx_norm : ‖x - xStar‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      exact mul_le_mul_of_nonneg_left hx_norm hq_nonneg
    _ ≤ r := by
      have hx_norm : ‖x - xStar‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg _) hx_norm
      nlinarith [hq_nonneg, hq_lt_one]

/-- Helper for Chapter14 Theorem 14.8.3: once the semismooth Newton method is well-defined on a
closed ball, every admissible Newton method with map `F` and initial point in that ball stays in
the same ball at every iterate. -/
lemma iterate_mem_closedBall_of_semismoothNewtonWellDefined
    {F : Point n → Point n} {xStar : Point n} {r : ℝ}
    (hWellDefined : SemismoothNewtonWellDefinedOnClosedBall F xStar r)
    (method : NonsmoothNewtonMethod n)
    (hMap : method.map = F)
    (hInitial : method.initialPoint ∈ Metric.closedBall xStar r) :
    ∀ k : ℕ, method.iterate k ∈ Metric.closedBall xStar r := by
  intro k
  induction k with
  | zero =>
      simpa [NonsmoothNewtonMethod.initialPoint] using hInitial
  | succ k hk =>
      have hSelected :
          method.selectedOperator k ∈ (∂ F) (method.iterate k) := by
        simpa [hMap] using method.selectedOperator_mem_at k
      have hStep :
          generalizedNewtonStep F (method.iterate k) (method.selectedOperator k)
              (method.selectedOperator_isInvertible_at k) ∈
            Metric.closedBall xStar r := by
        simpa [hMap] using hWellDefined.step_mem_closedBall hk hSelected
      simpa [hMap, method.iterate_succ_eq_generalizedNewtonStep] using hStep

/-- Helper for Chapter14 Theorem 14.8.3: once every admissible Newton step contracts the distance
to `xStar` by a fixed factor `q < 1` on the closed ball, every admissible semismooth Newton
method started in that ball converges to `xStar`. -/
lemma semismoothNewtonConvergesOnClosedBall_of_stepContraction
    (F : Point n → Point n) (xStar : Point n) (r q : ℝ)
    (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1)
    (hNonempty :
      ∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r → ((∂ F) x).Nonempty)
    (hInvertible :
      ∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : JacobianMap n⦄, V ∈ (∂ F) x → V.IsInvertible)
    (hStepContraction :
      ∀ ⦃x : Point n⦄, (hx : x ∈ Metric.closedBall xStar r) →
        ∀ ⦃V : JacobianMap n⦄, (hV : V ∈ (∂ F) x) →
          ‖generalizedNewtonStep F x V (hInvertible hx hV) - xStar‖ ≤
            q * ‖x - xStar‖) :
    SemismoothNewtonConvergesOnClosedBall F xStar r := by
  let hWellDefined :
      SemismoothNewtonWellDefinedOnClosedBall F xStar r :=
    semismoothNewtonWellDefinedOnClosedBall_of_stepContraction
      F xStar r q hq_nonneg hq_lt_one hNonempty hInvertible hStepContraction
  refine
    { wellDefined := hWellDefined
      tendsto_of_method := ?_ }
  intro method hMap hInitial
  have hIterateMem :
      ∀ k : ℕ, method.iterate k ∈ Metric.closedBall xStar r :=
    iterate_mem_closedBall_of_semismoothNewtonWellDefined hWellDefined method hMap hInitial
  have hContraction :
      ∀ k : ℕ, ‖method.iterate (k + 1) - xStar‖ ≤ q * ‖method.iterate k - xStar‖ := by
    intro k
    have hSelected :
        method.selectedOperator k ∈ (∂ F) (method.iterate k) := by
      simpa [hMap] using method.selectedOperator_mem_at k
    have hStep :
        ‖generalizedNewtonStep F (method.iterate k) (method.selectedOperator k)
            (method.selectedOperator_isInvertible_at k) - xStar‖ ≤
          q * ‖method.iterate k - xStar‖ := by
      simpa [hMap] using hStepContraction (hIterateMem k) hSelected
    simpa [hMap, method.iterate_succ_eq_generalizedNewtonStep] using hStep
  exact generalizedNewton_tendsto_of_contraction method.iterate xStar q hq_lt_one hContraction

/-- Helper for Chapter14 Theorem 14.8.3: along one fixed direction `u`, semismoothness at
`xStar` gives a small positive-time neighborhood where both the secant defect and every selected
generalized-Jacobian defect share the same witness `l`. This is the source local common-limit
statement rewritten into a concrete estimate usable by the Newton-step algebra. -/
lemma semismoothCommonWitnessNearDirection
    (F : Point n → Point n) (xStar u : Point n)
    (h_semismooth : SemismoothAt F xStar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ l : Point n,
      ∀ {u' : Point n} {t : ℝ}, u' ∈ Metric.ball u δ → t ∈ Set.Ioo (0 : ℝ) δ →
        ∀ {V : JacobianMap n}, V ∈ (∂ F) (xStar + t • u') →
          ‖F (xStar + t • u') - F xStar - t • l‖ ≤ ε * t ∧
            ‖V (t • u') - t • l‖ ≤ ε * t := by
  obtain ⟨l, hLinearization, hDifference⟩ := h_semismooth.existsCommonLimitFinite u
  have hLinearizationBase :
      ∀ᶠ q : Point n × ℝ in nhds u ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ {V : JacobianMap n}, V ∈ (∂ F) (xStar + q.2 • q.1) → ‖V q.1 - l‖ < ε :=
    (hLinearization.eventually_eval hε).mono fun _ h _ => h _
  have hDifferenceBase :
      ∀ᶠ q : Point n × ℝ in nhds u ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖semismoothDifferenceQuotient F xStar q - l‖ < ε := by
    exact hDifference.eventually (Metric.ball_mem_nhds l hε)
  let good : Set (Point n × ℝ) :=
    {q : Point n × ℝ |
      (∀ {V : JacobianMap n}, V ∈ (∂ F) (xStar + q.2 • q.1) → ‖V q.1 - l‖ < ε) ∧
        ‖semismoothDifferenceQuotient F xStar q - l‖ < ε}
  have hGood : good ∈ nhds u ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    change
      ∀ᶠ q : Point n × ℝ in nhds u ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ {V : JacobianMap n}, V ∈ (∂ F) (xStar + q.2 • q.1) → ‖V q.1 - l‖ < ε) ∧
          ‖semismoothDifferenceQuotient F xStar q - l‖ < ε
    filter_upwards [hLinearizationBase, hDifferenceBase] with q hqLinearization hqDifference
    exact ⟨hqLinearization, hqDifference⟩
  rcases Filter.mem_prod_iff.1 hGood with ⟨U, hU, T, hT, hUT⟩
  rcases Metric.mem_nhds_iff.1 hU with ⟨δu, hδu_pos, hUsub⟩
  rcases Metric.mem_nhdsWithin_iff.1 hT with ⟨δt, hδt_pos, hTsub⟩
  refine ⟨min δu δt, lt_min hδu_pos hδt_pos, l, ?_⟩
  intro u' t hu' ht V hV
  have huU : u' ∈ U := by
    exact hUsub (Metric.mem_ball.2 <| lt_of_lt_of_le (Metric.mem_ball.1 hu') (min_le_left _ _))
  have htBall : t ∈ Metric.ball (0 : ℝ) δt := by
    refine Metric.mem_ball.2 ?_
    simpa [Real.dist_eq, abs_of_pos ht.1] using lt_of_lt_of_le ht.2 (min_le_right _ _)
  have htT : t ∈ T := hTsub ⟨htBall, ht.1⟩
  have hPair : good (u', t) := hUT ⟨huU, htT⟩
  have hDifferenceEq :
      semismoothDifferenceQuotient F xStar (u', t) - l =
        (1 / t : ℝ) • (F (xStar + t • u') - F xStar - t • l) := by
    calc
      semismoothDifferenceQuotient F xStar (u', t) - l
          = (1 / t : ℝ) • (F (xStar + t • u') - F xStar) - (1 / t : ℝ) • (t • l) := by
              rw [semismoothDifferenceQuotient_apply, smul_smul, one_div,
                inv_mul_cancel₀ ht.1.ne', one_smul]
      _ = (1 / t : ℝ) • (F (xStar + t • u') - F xStar - t • l) := by
            rw [← smul_sub]
  have hDifferenceBound :
      ‖F (xStar + t • u') - F xStar - t • l‖ < ε * t := by
    have hNorm :
        ‖(1 / t : ℝ) • (F (xStar + t • u') - F xStar - t • l)‖ < ε := by
      simpa [hDifferenceEq] using hPair.2
    have hDiv :
        ‖F (xStar + t • u') - F xStar - t • l‖ / t < ε := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, div_eq_mul_inv, mul_comm, mul_left_comm,
        mul_assoc] using hNorm
    exact (div_lt_iff₀ ht.1).1 hDiv
  have hLinearizationBound :
      ‖V (t • u') - t • l‖ < ε * t := by
    have hVu : ‖V u' - l‖ < ε := hPair.1 hV
    have hEq : V (t • u') - t • l = t • (V u' - l) := by
      simp [map_smul, smul_sub]
    calc
      ‖V (t • u') - t • l‖ = t * ‖V u' - l‖ := by
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      _ < t * ε := mul_lt_mul_of_pos_left hVu ht.1
      _ = ε * t := by ring
  exact ⟨le_of_lt hDifferenceBound, le_of_lt hLinearizationBound⟩

/-- Helper for Chapter14 Theorem 14.8.3: compactness of the unit sphere upgrades the
direction-wise semismooth common-limit estimates into one uniform closed-ball witness estimate.
This is the exact bridge needed to control the two defect terms in one Newton step near `xStar`.
-/
lemma semismoothCommonWitnessSmallOnClosedBall
    (F : Point n → Point n) (xStar : Point n)
    (h_semismooth : SemismoothAt F xStar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {x : Point n}, x ∈ Metric.closedBall xStar r →
      ∀ {V : JacobianMap n}, V ∈ (∂ F) x →
        ∃ l : Point n,
          ‖F x - F xStar - l‖ ≤ ε * ‖x - xStar‖ ∧
            ‖V (x - xStar) - l‖ ≤ ε * ‖x - xStar‖ := by
  by_cases hSub : Subsingleton (Point n)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx V hV
    have hxEq : x = xStar := hSub.elim _ _
    subst hxEq
    refine ⟨0, ?_, ?_⟩
    · simp
    · simp
  · have hNontrivial : Nontrivial (Point n) := not_subsingleton_iff_nontrivial.mp hSub
    let sphere : Set (Point n) := Metric.sphere (0 : Point n) 1
    have hsphereCompact : IsCompact sphere := isCompact_sphere (0 : Point n) 1
    have hEach :
        ∀ u : sphere, ∃ δ > 0, ∃ l : Point n,
          ∀ {u' : Point n} {t : ℝ}, u' ∈ Metric.ball u.1 δ → t ∈ Set.Ioo (0 : ℝ) δ →
            ∀ {V : JacobianMap n}, V ∈ (∂ F) (xStar + t • u') →
              ‖F (xStar + t • u') - F xStar - t • l‖ ≤ ε * t ∧
                ‖V (t • u') - t • l‖ ≤ ε * t := by
      intro u
      simpa using
        semismoothCommonWitnessNearDirection F xStar u.1 h_semismooth hε
    classical
    choose δ hδpos l hl using hEach
    have hsphereCover : sphere ⊆ ⋃ u : sphere, Metric.ball u.1 (δ u) := by
      intro u hu
      refine Set.mem_iUnion.2 ?_
      refine ⟨⟨u, hu⟩, ?_⟩
      exact Metric.mem_ball.2 (by simpa using hδpos ⟨u, hu⟩)
    obtain ⟨s, hsCover⟩ :=
      hsphereCompact.elim_finite_subcover
        (fun u : sphere ↦ Metric.ball u.1 (δ u))
        (fun _ ↦ Metric.isOpen_ball) hsphereCover
    have hsNonempty : s.Nonempty := by
      have hExistsNe : ∃ w : Point n, w ≠ 0 := by
        rcases hNontrivial.exists_pair_ne with ⟨x, y, hxy⟩
        exact ⟨x - y, sub_ne_zero.mpr hxy⟩
      obtain ⟨w, hw⟩ : ∃ w : Point n, w ≠ 0 := hExistsNe
      let u₀ : Point n := ‖w‖⁻¹ • w
      have hu₀ : u₀ ∈ sphere := by
        simpa [sphere, u₀] using invNorm_smul_mem_sphere_zero_one hw
      have hu₀Cover : u₀ ∈ ⋃ u ∈ s, Metric.ball u.1 (δ u) := hsCover hu₀
      rcases Set.mem_iUnion.1 hu₀Cover with ⟨u, hu⟩
      rcases Set.mem_iUnion.1 hu with ⟨huIn, _⟩
      exact ⟨u, huIn⟩
    let ρ : ℝ := (s.image fun u : sphere ↦ δ u).min' (s.image_nonempty.mpr hsNonempty)
    have hρ_pos : 0 < ρ := by
      have hρ_mem : ρ ∈ s.image fun u : sphere ↦ δ u :=
        Finset.min'_mem _ _
      rcases Finset.mem_image.1 hρ_mem with ⟨u, hu, huρ⟩
      simpa [huρ] using hδpos u
    refine ⟨ρ / 2, by linarith, ?_⟩
    intro x hx V hV
    by_cases hxEq : x = xStar
    · subst hxEq
      refine ⟨0, ?_, ?_⟩
      · simp
      · simp
    · let h : Point n := x - xStar
      let t : ℝ := ‖h‖
      let u : Point n := ‖h‖⁻¹ • h
      have hh_ne : h ≠ 0 := by
        dsimp [h]
        exact sub_ne_zero.mpr hxEq
      have huSphere : u ∈ sphere := by
        simpa [sphere, h, u] using invNorm_smul_mem_sphere_zero_one hh_ne
      have huCover : u ∈ ⋃ v ∈ s, Metric.ball v.1 (δ v) := hsCover huSphere
      rcases Set.mem_iUnion.1 huCover with ⟨v, hv⟩
      rcases Set.mem_iUnion.1 hv with ⟨hvIn, huvBall⟩
      have ht_pos : 0 < t := by
        dsimp [t, h]
        exact norm_pos_iff.mpr hh_ne
      have ht_le : t ≤ ρ / 2 := by
        dsimp [t, h]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have ht_lt : t < ρ := by linarith
      have hρ_le : ρ ≤ δ v := by
        exact Finset.min'_le (s.image fun u : sphere ↦ δ u) (δ v)
          (Finset.mem_image.mpr ⟨v, hvIn, rfl⟩)
      have ht_lt_v : t < δ v := lt_of_lt_of_le ht_lt hρ_le
      have htu : t • u = h := by
        dsimp [t, u, h]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh_ne), one_smul]
      have hxRepr : xStar + t • u = x := by
        calc
          xStar + t • u = xStar + h := by rw [htu]
          _ = x := by
            dsimp [h]
            abel
      rcases hl v huvBall ⟨ht_pos, ht_lt_v⟩ (by simpa [hxRepr] using hV) with
        ⟨hFx, hVx⟩
      refine ⟨t • l v, ?_, ?_⟩
      · simpa [hxRepr, h, t] using hFx
      · simpa [htu, h, t] using hVx

/-- Helper for Chapter14 Theorem 14.8.3: the local semismooth Newton hypotheses reduce the
local-convergence theorem to one uniform closed-ball contraction estimate for admissible Newton
steps. Once this bridge is proved, parts `(1)` and `(2)` are pure packaging through the existing
closed-ball owners. -/
lemma newtonStepContractsOnClosedBall
    (F : Point n → Point n) (xStar : Point n)
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar) :
    ∃ r > 0, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      (∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r → ((∂ F) x).Nonempty) ∧
      (∀ ⦃x : Point n⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : JacobianMap n⦄, V ∈ (∂ F) x → V.IsInvertible) ∧
      (∀ ⦃x : Point n⦄, (hx : x ∈ Metric.closedBall xStar r) →
        ∀ ⦃V : JacobianMap n⦄, (hV : V ∈ (∂ F) x) →
          ∀ (hVInv : V.IsInvertible),
            ‖generalizedNewtonStep F x V hVInv - xStar‖ ≤ q * ‖x - xStar‖) := by
  rcases existsInverseControlClosedBall F xStar h_assumptions with
    ⟨r₀, hr₀, β, hβ_nonneg, hInverseControl⟩
  let ε : ℝ := 1 / (4 * (β + 1))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hdenom : 0 < 4 * (β + 1) := by
      nlinarith
    exact one_div_pos.mpr hdenom
  rcases semismoothCommonWitnessSmallOnClosedBall F xStar h_assumptions.semismoothAt hε_pos with
    ⟨r₁, hr₁, hWitness⟩
  let q : ℝ := 2 * β * ε
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq_eq : q = β / (2 * (β + 1)) := by
    dsimp [q, ε]
    field_simp [show β + 1 ≠ 0 by linarith]
    ring
  have hq_lt_one : q < 1 := by
    rw [hq_eq]
    have hdenom : 0 < 2 * (β + 1) := by
      nlinarith
    have hlt : β < 2 * (β + 1) := by
      nlinarith
    exact (div_lt_iff₀ hdenom).2 (by simpa using hlt)
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, q, hq_nonneg, hq_lt_one, ?_, ?_, ?_⟩
  · intro x hx
    have hx₀ : x ∈ Metric.closedBall xStar r₀ := by
      refine Metric.mem_closedBall.2 ?_
      calc
        dist x xStar ≤ min r₀ r₁ := by simpa [Metric.mem_closedBall] using hx
        _ ≤ r₀ := min_le_left _ _
    exact (hInverseControl hx₀).1
  · intro x hx V hV
    have hx₀ : x ∈ Metric.closedBall xStar r₀ := by
      refine Metric.mem_closedBall.2 ?_
      calc
        dist x xStar ≤ min r₀ r₁ := by simpa [Metric.mem_closedBall] using hx
        _ ≤ r₀ := min_le_left _ _
    exact ((hInverseControl hx₀).2 hV).1
  · intro x hx V hV hVInv
    have hx₀ : x ∈ Metric.closedBall xStar r₀ := by
      refine Metric.mem_closedBall.2 ?_
      calc
        dist x xStar ≤ min r₀ r₁ := by simpa [Metric.mem_closedBall] using hx
        _ ≤ r₀ := min_le_left _ _
    have hx₁ : x ∈ Metric.closedBall xStar r₁ := by
      refine Metric.mem_closedBall.2 ?_
      calc
        dist x xStar ≤ min r₀ r₁ := by simpa [Metric.mem_closedBall] using hx
        _ ≤ r₁ := min_le_right _ _
    rcases hWitness hx₁ hV with ⟨l, hFx, hVx⟩
    have hInvBound : ‖V.inverse‖ ≤ β := ((hInverseControl hx₀).2 hV).2
    have hStepEq :
        generalizedNewtonStep F x V hVInv - xStar =
          V.inverse (V (x - xStar) - (F x - F xStar)) := by
      calc
        generalizedNewtonStep F x V hVInv - xStar
            = (x - xStar) - V.inverse (F x) := by
                simp [generalizedNewtonStep_eq, sub_eq_add_neg, add_assoc, add_left_comm,
                  add_comm]
        _ = V.inverse (V (x - xStar)) - V.inverse (F x) := by
              rw [hVInv.inverse_apply_self]
        _ = V.inverse (V (x - xStar) - F x) := by
              simp [map_sub]
        _ = V.inverse (V (x - xStar) - (F x - F xStar)) := by
              simp [h_assumptions.map_eq_zero]
    have hDefectEq :
        V (x - xStar) - (F x - F xStar) =
          (V (x - xStar) - l) - (F x - F xStar - l) := by
      abel
    have hDefectBound :
        ‖V (x - xStar) - (F x - F xStar)‖ ≤ 2 * ε * ‖x - xStar‖ := by
      calc
        ‖V (x - xStar) - (F x - F xStar)‖
            = ‖(V (x - xStar) - l) - (F x - F xStar - l)‖ := by
                rw [hDefectEq]
        _ ≤ ‖V (x - xStar) - l‖ + ‖F x - F xStar - l‖ := norm_sub_le _ _
        _ ≤ ε * ‖x - xStar‖ + ε * ‖x - xStar‖ := add_le_add hVx hFx
        _ = 2 * ε * ‖x - xStar‖ := by ring
    calc
      ‖generalizedNewtonStep F x V hVInv - xStar‖
          = ‖V.inverse (V (x - xStar) - (F x - F xStar))‖ := by
              rw [hStepEq]
      _ ≤ ‖V.inverse‖ * ‖V (x - xStar) - (F x - F xStar)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ β * ‖V (x - xStar) - (F x - F xStar)‖ :=
        mul_le_mul_of_nonneg_right hInvBound (norm_nonneg _)
      _ ≤ β * (2 * ε * ‖x - xStar‖) :=
        mul_le_mul_of_nonneg_left hDefectBound hβ_nonneg
      _ = q * ‖x - xStar‖ := by
        dsimp [q]
        ring

end Chapter14Theorem1483
