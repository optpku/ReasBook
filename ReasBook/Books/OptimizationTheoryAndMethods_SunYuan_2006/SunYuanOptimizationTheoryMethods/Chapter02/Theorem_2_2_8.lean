/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_2_7
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_2
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_8.ConvergenceRates

noncomputable section

open Filter
open scoped Gradient

section

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
  [CompleteSpace Point]

-- Domain sampling:
-- * primary domain: local linear convergence for exact line-search iterates converging to a
--   minimizer;
-- * owner declarations inspected in this domain:
--   `IsExactLineSearchStepOnNonnegativeRay` from Chapter 2,
--   the global minimizer owner `IsMinOn`,
--   the local minimizer owner `IsLocalMin` used by `Lemma_2_2_7`,
--   the Chapter 3 convergence owners `HasEventuallyLinearConvergenceTo`,
--   `HasLinearConvergenceTo`,
--   and the Chapter 1 rate owners `rAtLeastLinearConvergenceTo`,
--   `IsNonnegErrorMajorant`, `HasQLinearConvergenceTo`,
--   `rLinearConvergenceTo`, `rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant`;
-- * triage:
--   * source-facing data: the iterate, direction, and step sequences with a minimizer of `f`
--     together with the local regularity/Hessian hypotheses from the textbook statement and
--     the tail-uniform angle-gap bridge used in line `(2.2.27)`;
--   * core/canonical owner for the source conclusion "at least linearly": the Chapter 1 owner
--     `rAtLeastLinearConvergenceTo`;
--   * stricter derived companions only: the global contraction owner
--     `HasLinearConvergenceTo`, and the Chapter 1 rate owner `rLinearConvergenceTo` together
--     with its equivalent nonnegative `Q`-linear majorant witness; these require the same
--     source-facing eventual angle-gap bridge together with additional rate data beyond the
--     labeled at-least-`R`-linear conclusion;
-- * primitive data are the iterate, direction, and step sequences together with the local
--   regularity/Hessian hypotheses and eventual angle-gap control near the limiting minimizer.
--   The scalar majorant witness and the strict `R`-linear rate remain derived API beyond the
--   source-facing theorem.

variable (f : Point → ℝ) (x d : ℕ → Point) (α : ℕ → ℝ) (xStar : Point) (ε m M μ : ℝ)
variable
  (h_descent : ∀ k : ℕ, ∇ f (x k) ≠ 0 → IsDescentDirectionAt f (x k) (d k))
  (h_exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
  (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
  (h_hasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (x k)) (x k))
  (h_tendsto : Tendsto x atTop (nhds xStar))
  (hMin : IsMinOn f Set.univ xStar)
  (h_localMin : IsLocalMin f xStar)
  (hμ : 0 < μ)
  (h_angle :
    ∀ k : ℕ, ∇ f (x k) ≠ 0 →
      InnerProductGeometry.angle (d k) (-(∇ f (x k))) ≤ Real.pi / 2 - μ)
  (hε : 0 < ε)
  (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
  (hm : 0 < m)
  (h_hessianLower :
    ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
      m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
  (h_hessianUpper :
    ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
      inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ))

include f x d α xStar ε m M μ h_descent h_exactLineSearch h_update h_hasGradientAt h_tendsto
  hMin h_localMin hμ h_angle hε hC2 hm h_hessianLower h_hessianUpper

namespace ExactLineSearchLocalConvergence

omit [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
  f x d α xStar ε m M μ h_descent h_exactLineSearch h_update h_hasGradientAt h_tendsto
  hMin h_localMin hμ h_angle hε hC2 hm h_hessianLower h_hessianUpper in
/-- Helper for Theorem 2 2 8: a nonnegative `Q`-linear majorant on a shifted tail yields a
geometric tail bound for the original sequence. -/
private theorem tailGeometricBoundOfShiftedNonnegQLinearMajorant
    {F : Type*}
    [NormedAddCommGroup F]
    {x : ℕ → F}
    {xStar : F}
    {N : ℕ}
    {q : ℕ → ℝ}
    (hMajorant : IsNonnegErrorMajorant (fun n ↦ x (N + n)) xStar q)
    (hq : HasQLinearConvergenceTo q 0) :
    ∃ Nq : ℕ, ∃ β > 0, β < 1 ∧ ∀ n : ℕ, ‖x (N + Nq + n) - xStar‖ ≤ q Nq * β ^ n := by
  rcases hq with ⟨β, hβ1, hβOrder⟩
  obtain ⟨γ, hβγ, hγ1⟩ := exists_between hβ1
  have hγ0 : 0 < γ := lt_trans hβOrder.beta_pos hβγ
  have hqNonneg : ∀ k : ℕ, 0 ≤ q k := hMajorant.1
  -- Control the scalar ratios on a tail by a fixed `γ < 1`.
  have hratioEvent :
      ∀ᶠ k in atTop, qErrorRatio q 0 1 k < γ :=
    hβOrder.ratio_tendsto.eventually (Iio_mem_nhds hβγ)
  have hnonzeroEvent : ∀ᶠ k in atTop, q k ≠ 0 := hβOrder.eventually_ne
  rcases eventually_atTop.1 (hratioEvent.and hnonzeroEvent) with ⟨Nq, hNq⟩
  refine ⟨Nq, γ, hγ0, hγ1, ?_⟩
  intro n
  have hqTail : q (Nq + n) ≤ q Nq * γ ^ n := by
    induction n with
    | zero =>
        simp
    | succ n ihn =>
        rcases hNq (Nq + n) (Nat.le_add_right Nq n) with ⟨hkRatio, hkNe⟩
        have hkPos : 0 < q (Nq + n) := lt_of_le_of_ne (hqNonneg _) (Ne.symm hkNe)
        have hstep : q (Nq + n + 1) ≤ γ * q (Nq + n) := by
          have hkRatio' :
              q (Nq + n + 1) / q (Nq + n) < γ := by
            simpa [qErrorRatio_apply, abs_of_nonneg, hqNonneg (Nq + n),
              hqNonneg (Nq + n + 1)] using hkRatio
          exact (div_lt_iff₀ hkPos).1 hkRatio' |>.le
        calc
          q (Nq + (n + 1)) = q (Nq + n + 1) := by simp [Nat.add_assoc]
          _ ≤ γ * q (Nq + n) := hstep
          _ ≤ γ * (q Nq * γ ^ n) := by
                gcongr
          _ = q Nq * γ ^ (n + 1) := by
                calc
                  γ * (q Nq * γ ^ n) = q Nq * (γ * γ ^ n) := by ring
                  _ = q Nq * γ ^ (n + 1) := by rw [← pow_succ']
  -- Transfer the scalar tail estimate back to the original error sequence.
  calc
    ‖x (N + Nq + n) - xStar‖ ≤ q (Nq + n) := by
      simpa [Nat.add_assoc] using hMajorant.2 (Nq + n)
    _ ≤ q Nq * γ ^ n := hqTail

omit μ h_localMin hμ h_angle f x d α xStar ε m M h_descent h_exactLineSearch h_update
  h_hasGradientAt h_tendsto hMin hε hC2 hm h_hessianLower h_hessianUpper in
/-- Helper for Theorem 2 2 8: the eventual angle-gap hypothesis yields a Chapter 1
nonnegative `Q`-linear majorant by shifting to the uniform tail and padding the finite prefix
afterwards. -/
private theorem existsNonnegQLinearMajorant_of_eventualAngleGapAux
    (f : Point → ℝ)
    (x d : ℕ → Point)
    (α : ℕ → ℝ)
    (xStar : Point)
    (ε m M : ℝ)
    (h_descent : ∀ k : ℕ, ∇ f (x k) ≠ 0 → IsDescentDirectionAt f (x k) (d k))
    (h_exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_hasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (x k)) (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (hMin : IsMinOn f Set.univ xStar)
    (h_angle_tail :
      ∃ μ' > 0, ∀ᶠ k in atTop, ∇ f (x k) ≠ 0 →
        InnerProductGeometry.angle (d k) (-(∇ f (x k))) ≤ Real.pi / 2 - μ')
    (hε : 0 < ε)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hm : 0 < m)
    (h_hessianLower :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (h_hessianUpper :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ)) :
    ∃ q : ℕ → ℝ, IsNonnegErrorMajorant x xStar q ∧ HasQLinearConvergenceTo q 0 := by
  rcases h_angle_tail with ⟨μ', hμ', htail⟩
  rcases eventually_atTop.1 htail with ⟨N, hN⟩
  let xTail : ℕ → Point := fun k ↦ x (N + k)
  let dTail : ℕ → Point := fun k ↦ d (N + k)
  let αTail : ℕ → ℝ := fun k ↦ α (N + k)
  have hUnivNhds : Set.univ ∈ nhds xStar := by
    simp
  have hLocalMin : IsLocalMin f xStar := hMin.isLocalMin hUnivNhds
  have hTailDescent :
      ∀ k : ℕ, ∇ f (xTail k) ≠ 0 → IsDescentDirectionAt f (xTail k) (dTail k) := by
    intro k hk
    simpa [xTail, dTail] using h_descent (N + k) hk
  have hTailExactLineSearch :
      ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (xTail k) (dTail k) (αTail k) := by
    intro k
    simpa [xTail, dTail, αTail] using h_exactLineSearch (N + k)
  have hTailUpdate : ∀ k : ℕ, xTail (k + 1) = xTail k + αTail k • dTail k := by
    intro k
    simpa [xTail, dTail, αTail, Nat.add_assoc] using h_update (N + k)
  have hTailHasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (xTail k)) (xTail k) := by
    intro k
    simpa [xTail] using h_hasGradientAt (N + k)
  have hTailTendsto : Tendsto xTail atTop (nhds xStar) := by
    simpa [xTail, Nat.add_comm] using (tendsto_add_atTop_iff_nat N).2 h_tendsto
  have hTailAngle :
      ∀ k : ℕ, ∇ f (xTail k) ≠ 0 →
        InnerProductGeometry.angle (dTail k) (-(∇ f (xTail k))) ≤ Real.pi / 2 - μ' := by
    intro k hk
    simpa [xTail, dTail] using hN (N + k) (Nat.le_add_right N k) hk
  have hTailHessianLower :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y) := by
    intro z hz y
    exact h_hessianLower hz y
  have hTailHessianUpper :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ) := by
    intro z hz y
    exact h_hessianUpper hz y
  -- Shift to the tail where the angle bound is uniform, then recover the whole sequence by
  -- padding the finite prefix with one geometric constant.
  rcases
      ExactLineSearchLocalConvergence.existsNonnegQLinearMajorant_of_localExactLineSearchTail
        (f := f)
        (x := xTail)
        (d := dTail)
        (α := αTail)
        (xStar := xStar)
        (ε := ε)
        (m := m)
        (M := M)
        (μ := μ')
        (h_descent := hTailDescent)
        (h_exactLineSearch := hTailExactLineSearch)
        (h_update := hTailUpdate)
        (h_hasGradientAt := hTailHasGradientAt)
        (h_tendsto := hTailTendsto)
        (h_localMin := hLocalMin)
        (hμ := hμ')
        (h_angle := hTailAngle)
        (hε := hε)
        (hC2 := hC2)
        (hm := hm)
        (h_hessianLower := hTailHessianLower)
        (h_hessianUpper := hTailHessianUpper) with
    ⟨qTail, hMajorantTail, hqTail⟩
  rcases
      tailGeometricBoundOfShiftedNonnegQLinearMajorant
        (x := x)
        (xStar := xStar)
        (N := N)
        (q := qTail)
        hMajorantTail hqTail with
    ⟨Nq, β, hβ0, hβ1, hTailBound⟩
  have hWholeTailBound :
      ∀ n : ℕ, ‖x ((N + Nq) + n) - xStar‖ ≤ qTail Nq * β ^ n := by
    intro n
    simpa [Nat.add_assoc] using hTailBound n
  exact
    qLinearMajorant_of_geometricTail
      (x := x)
      (xStar := xStar)
      (N := N + Nq)
      (K := qTail Nq)
      (β := β)
      hβ0 hβ1 hWholeTailBound

omit μ h_localMin hμ h_angle h_descent h_exactLineSearch h_update h_hasGradientAt h_tendsto
  hMin hε hC2 hm h_hessianLower h_hessianUpper in
/-- Theorem 2 2 8

Chapter02 Theorem 2.2.8: let `x` be generated by the exact-line-search scheme of
Chapter02 Algorithm 2.2.1 and converge to the minimizer `xStar` of `f`. Assume `f` is twice
continuously differentiable on a neighborhood ball `Metric.ball xStar ε`, and that its Hessian
quadratic form satisfies the local bounds
`m * ‖y‖^2 ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖^2` with `0 < m`. If, eventually,
the search directions keep a uniform positive angle gap from `π / 2` relative to
`-∇ f (x k)`, then the exact-line-search iterates `x` converge, at least, linearly to
`xStar`. -/
theorem chapter02_theorem_2_2_8
    (h_descent : ∀ k : ℕ, ∇ f (x k) ≠ 0 → IsDescentDirectionAt f (x k) (d k))
    (h_exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_hasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (x k)) (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (hMin : IsMinOn f Set.univ xStar)
    (h_angle_tail :
      ∃ μ' > 0, ∀ᶠ k in atTop, ∇ f (x k) ≠ 0 →
        InnerProductGeometry.angle (d k) (-(∇ f (x k))) ≤ Real.pi / 2 - μ')
    (hε : 0 < ε)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hm : 0 < m)
    (h_hessianLower :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (h_hessianUpper :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ)) :
    rAtLeastLinearConvergenceTo x xStar := by
  -- Convert the eventual-angle hypothesis into a scalar majorant witness for Chapter 1.
  rcases
      existsNonnegQLinearMajorant_of_eventualAngleGapAux
        (f := f)
        (x := x)
        (d := d)
        (α := α)
        (xStar := xStar)
        (ε := ε)
        (m := m)
        (M := M)
        (h_descent := h_descent)
        (h_exactLineSearch := h_exactLineSearch)
        (h_update := h_update)
        (h_hasGradientAt := h_hasGradientAt)
        (h_tendsto := h_tendsto)
        (hMin := hMin)
        (h_angle_tail := h_angle_tail)
        (hε := hε)
        (hC2 := hC2)
        (hm := hm)
        (h_hessianLower := h_hessianLower)
        (h_hessianUpper := h_hessianUpper) with
    ⟨q, hMajorant, hq⟩
  -- Package that witness with the standard at-least-`R`-linear equivalence.
  exact
    (rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).2
      ⟨q, hMajorant, hq⟩

omit μ h_localMin hμ h_angle h_descent h_exactLineSearch h_update h_hasGradientAt h_tendsto
  hMin hε hC2 hm h_hessianLower h_hessianUpper in
/-- Companion strengthening of Chapter02 Theorem 2.2.8: if the first `R`-rate is strictly
positive, so the eventual-angle conclusion is neither finite termination nor a superlinear tail,
then the same setup strengthens to the strict Chapter 1 `R`-linear owner. -/
theorem rLinear_of_eventualAngleGap
    (h_descent : ∀ k : ℕ, ∇ f (x k) ≠ 0 → IsDescentDirectionAt f (x k) (d k))
    (h_exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_hasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (x k)) (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (hMin : IsMinOn f Set.univ xStar)
    (h_angle_tail :
      ∃ μ' > 0, ∀ᶠ k in atTop, ∇ f (x k) ≠ 0 →
        InnerProductGeometry.angle (d k) (-(∇ f (x k))) ≤ Real.pi / 2 - μ')
    (hε : 0 < ε)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hm : 0 < m)
    (h_hessianLower :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (h_hessianUpper :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ))
    (hRpos : 0 < R[1] x xStar) :
    rLinearConvergenceTo x xStar := by
  -- Reuse the auxiliary scalar majorant and add the strict positivity clause on `R[1]`.
  rcases
      existsNonnegQLinearMajorant_of_eventualAngleGapAux
        (f := f)
        (x := x)
        (d := d)
        (α := α)
        (xStar := xStar)
        (ε := ε)
        (m := m)
        (M := M)
        (h_descent := h_descent)
        (h_exactLineSearch := h_exactLineSearch)
        (h_update := h_update)
        (h_hasGradientAt := h_hasGradientAt)
        (h_tendsto := h_tendsto)
        (hMin := hMin)
        (h_angle_tail := h_angle_tail)
        (hε := hε)
        (hC2 := hC2)
        (hm := hm)
        (h_hessianLower := h_hessianLower)
        (h_hessianUpper := h_hessianUpper) with
    ⟨q, hMajorant, hq⟩
  exact
    (rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).2
      ⟨hRpos, ⟨q, hMajorant, hq⟩⟩

omit μ h_localMin hμ h_angle h_descent h_exactLineSearch h_update h_hasGradientAt h_tendsto
  hMin hε hC2 hm h_hessianLower h_hessianUpper in
/-- Companion strengthening of Chapter02 Theorem 2.2.8: under the additional hypothesis
`0 < R[1] x xStar`, the stricter `R`-linear conclusion in the same eventual-angle setup is
equivalently the existence of a nonnegative scalar majorant whose values converge `Q`-linearly
to `0`. -/
theorem existsNonnegQLinearMajorant_of_eventualAngleGap
    (h_descent : ∀ k : ℕ, ∇ f (x k) ≠ 0 → IsDescentDirectionAt f (x k) (d k))
    (h_exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_hasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (x k)) (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (hMin : IsMinOn f Set.univ xStar)
    (h_angle_tail :
      ∃ μ' > 0, ∀ᶠ k in atTop, ∇ f (x k) ≠ 0 →
        InnerProductGeometry.angle (d k) (-(∇ f (x k))) ≤ Real.pi / 2 - μ')
    (hε : 0 < ε)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hm : 0 < m)
    (h_hessianLower :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (h_hessianUpper :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ))
    (hRpos : 0 < R[1] x xStar) :
    ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧ HasQLinearConvergenceTo q 0 := by
  rcases
      existsNonnegQLinearMajorant_of_eventualAngleGapAux
        (f := f)
        (x := x)
        (d := d)
        (α := α)
        (xStar := xStar)
        (ε := ε)
        (m := m)
        (M := M)
        (h_descent := h_descent)
        (h_exactLineSearch := h_exactLineSearch)
        (h_update := h_update)
        (h_hasGradientAt := h_hasGradientAt)
        (h_tendsto := h_tendsto)
        (hMin := hMin)
        (h_angle_tail := h_angle_tail)
        (hε := hε)
        (hC2 := hC2)
        (hm := hm)
        (h_hessianLower := h_hessianLower)
        (h_hessianUpper := h_hessianUpper) with
    ⟨q, hMajorant, hq⟩
  have hLinear :
      rLinearConvergenceTo x xStar := by
    exact
      (rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).2
        ⟨hRpos, ⟨q, hMajorant, hq⟩⟩
  -- The Chapter 1 exact-owner implication converts the strict `R`-linear rate into a
  -- nonnegative `Q`-linear scalar majorant.
  exact rLinearConvergenceTo_imp_exists_nonneg_qLinearMajorant x xStar hLinear

end ExactLineSearchLocalConvergence

end
