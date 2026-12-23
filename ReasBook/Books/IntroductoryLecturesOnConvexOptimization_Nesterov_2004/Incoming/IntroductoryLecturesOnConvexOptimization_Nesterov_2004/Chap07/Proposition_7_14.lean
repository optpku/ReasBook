/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_10

import ReasLib.Analysis.Convex.AbsLinearLogSumExp

open scoped BigOperators Gradient

universe u v

/- Proposition 7.14 lies in the chapter's finite max-absolute-linear / symmetric log-sum-exp
smoothing domain.

Sampled owner-style declarations:
- `maxTypeObjective` in `Chap02/Lemma_2_18`, specialized to the finite objective
  `x ↦ max_i |⟪a_i, x⟫|`;
- `gradient` from `Mathlib/Analysis/Calculus/Gradient/Basic`, the canonical first-order owner on
  a real Hilbert space;
- `hessian` in `Chap01/Definition_1_4_16`, the chapter's intrinsic second-order owner.

Best owner abstraction:
- source-facing: the symmetric log-sum-exp smoothing of
  `maxTypeObjective (fun i x ↦ |⟪aᵢ, x⟫|)`;
- core/canonical: the positive-parameter finite-family smoothing owner
  `absLinearLogSumExp μ a : E → ℝ`;
- bridge/view: the gradient and Hessian formulas below.

Primitive data:
- a finite family `a : ι → E`;
- a positive smoothing parameter `μ : {μ : ℝ // 0 < μ}`.

Derived API:
- the symmetric exponential summand `absLinearLogSumExpPairWeight`;
- the normalization factor `absLinearLogSumExpOmega`;
- the coefficient `absLinearLogSumExpLambda`;
- the smoothing owner `absLinearLogSumExp μ a`;
- the smoothness, gradient, and Hessian formulas.

This owner is kept at the finite-family real inner-product-space level. The coordinate model
`Fin m → EuclideanSpace ℝ (Fin n)` is a downstream specialization, not primitive data here. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_14.lean
The symmetric log-sum-exp smoothing is twice continuously differentiable. Its
gradient is the signed-weight sum, and its Hessian quadratic form is the
weighted second moment minus the squared signed mean, scaled by `1 / μ`. -/
#check (@_root_.absLinearLogSumExp_contDiff :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E),
    ContDiff ℝ 2 (absLinearLogSumExp μ a))

#check (@_root_.absLinearLogSumExp_gradient_eq :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [CompleteSpace E]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x : E),
    ∇ (absLinearLogSumExp μ a) x =
      ∑ i, absLinearLogSumExpLambda μ a i x • a i)

#check (@_root_.absLinearLogSumExp_hessian_quadraticForm_eq :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [CompleteSpace E]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x h : E),
    inner ℝ (hessian (absLinearLogSumExp μ a) x h) h =
      (1 / (μ : ℝ)) *
          ∑ i,
            ((inner ℝ (a i) h) ^ (2 : ℕ) / absLinearLogSumExpOmega μ a x) *
              absLinearLogSumExpPairWeight μ a i x -
        (1 / (μ : ℝ)) *
          (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) ^ (2 : ℕ))

#check (@_root_.absLinearLogSumExpPairWeight :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    {μ : ℝ // 0 < μ} → (ι → E) → ι → E → ℝ)

#check (@_root_.absLinearLogSumExpPairWeight_eq :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι) (x : E),
    absLinearLogSumExpPairWeight μ a i x =
      Real.exp (inner ℝ (a i) x / (μ : ℝ)) + Real.exp (-(inner ℝ (a i) x / (μ : ℝ))))

#check (@_root_.absLinearLogSumExpOmega :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι],
    {μ : ℝ // 0 < μ} → (ι → E) → E → ℝ)

#check (@_root_.absLinearLogSumExpOmega_eq :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x : E),
    absLinearLogSumExpOmega μ a x = ∑ i, absLinearLogSumExpPairWeight μ a i x)

#check (@_root_.absLinearLogSumExpLambda :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι],
    {μ : ℝ // 0 < μ} → (ι → E) → ι → E → ℝ)

#check (@_root_.absLinearLogSumExpLambda_eq :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι) (x : E),
    absLinearLogSumExpLambda μ a i x =
      (Real.exp (inner ℝ (a i) x / (μ : ℝ)) - Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) /
        absLinearLogSumExpOmega μ a x)

#check (@_root_.absLinearLogSumExp :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι],
    {μ : ℝ // 0 < μ} → (ι → E) → E → ℝ)

#check (@_root_.absLinearLogSumExp_apply :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x : E),
    absLinearLogSumExp μ a x = (μ : ℝ) * Real.log (absLinearLogSumExpOmega μ a x))

#check (@_root_.absLinearLogSumExpPairWeight_contDiff :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι),
    ContDiff ℝ 2 (absLinearLogSumExpPairWeight μ a i))

#check (@_root_.absLinearLogSumExpOmega_contDiff :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E),
    ContDiff ℝ 2 (absLinearLogSumExpOmega μ a))

#check (@_root_.absLinearLogSumExp_eq_zero_of_isEmpty :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E),
    IsEmpty ι → absLinearLogSumExp μ a = fun _ ↦ 0)

#check (@_root_.absLinearLogSumExpOmega_pos :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) [Nonempty ι] (x : E),
    0 < absLinearLogSumExpOmega μ a x)

#check (@_root_.ContDiffAt.differentiableAt_gradient_of_two :
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : E},
    ContDiffAt ℝ 2 f x → DifferentiableAt ℝ (∇ f) x)

#check (@_root_.absLinearLogSumExp_secondDirectionalDerivative_eq :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [CompleteSpace E]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x h : E),
    secondDirectionalDerivative (absLinearLogSumExp μ a) x h =
      (1 / (μ : ℝ)) *
          ∑ i,
            ((inner ℝ (a i) h) ^ (2 : ℕ) / absLinearLogSumExpOmega μ a x) *
              absLinearLogSumExpPairWeight μ a i x -
        (1 / (μ : ℝ)) *
          (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) ^ (2 : ℕ))
