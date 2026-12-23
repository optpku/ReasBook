/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_2
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_5
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_1_extra_1
import Mathlib.Data.Real.Basic
import ReasLib.Optimization.Algorithms.BarzilaiBorwein

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_1_9.lean:
Chapter03 Algorithm 3.1.9 gives the Barzilai-Borwein gradient algorithm with nonmonotone
line search. Step 0 supplies the starting point, tolerance, memory, shrink bounds, and spectral
cutoffs. When the gradient norm exceeds the tolerance, Step 2 resets the spectral parameter
outside the closed cutoff interval and Step 3 takes the reciprocal trial step. Steps 4 and 5
select the first trial satisfying the nonmonotone Armijo inequality, using the recorded shrink
factors on the scaled steepest-descent direction, and update the iterate with that step.
Step 6 uses the forward gradient difference in the spectral quotient. The accepted step and
gradient difference are derived from the recorded run data.
-/
#check (_root_.BarzilaiBorwein.Run :
  (E : Type u) → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] → [CompleteSpace E] → Type u)

#check (_root_.BarzilaiBorwein.Params : Type u → Type u)

#check (@_root_.BarzilaiBorwein.Params.trialAlpha :
  {E : Type u} → BarzilaiBorwein.Params E → ℝ → ℝ)

#check (@_root_.BarzilaiBorwein.Params.trialStep :
  {E : Type u} → BarzilaiBorwein.Params E → ℝ → ℝ)

#check (@_root_.BarzilaiBorwein.Params.trialAlpha_pos :
  ∀ {E : Type u}
    (params : BarzilaiBorwein.Params E)
    (αk : ℝ),
    0 < BarzilaiBorwein.Params.trialAlpha params αk)

#check (@_root_.BarzilaiBorwein.Params.trialStep_pos :
  ∀ {E : Type u}
    (params : BarzilaiBorwein.Params E)
    (αk : ℝ),
    0 < BarzilaiBorwein.Params.trialStep params αk)

#check (_root_.BarzilaiBorwein.acceptedScale : ℝ → (ℕ → List ℝ) → ℕ → ℝ)

#check (@_root_.BarzilaiBorwein.Params.stepSize :
  {E : Type u} → BarzilaiBorwein.Params E → (ℕ → ℝ) → (ℕ → List ℝ) → ℕ → ℝ)

#check (@_root_.BarzilaiBorwein.Params.accepts :
  {E : Type u} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] → [CompleteSpace E] →
    BarzilaiBorwein.Params E → (E → ℝ) → (ℕ → E) → ℕ → ℝ → Prop)

#check (@_root_.BarzilaiBorwein.Params.acceptable :
  {E : Type u} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] → [CompleteSpace E] →
    BarzilaiBorwein.Params E → (E → ℝ) → (ℕ → E) → ℕ → ℝ → ℝ → E → Prop)

#check (@_root_.BarzilaiBorwein.Params.acceptable_iff_accepts :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (params : BarzilaiBorwein.Params E) (f : E → ℝ) (x : ℕ → E) (k : ℕ) (αk scale : ℝ),
    BarzilaiBorwein.Params.acceptable params f x k αk scale
        (GradientDescent.update f (scale * BarzilaiBorwein.Params.trialStep params αk) (x k)) ↔
      BarzilaiBorwein.Params.accepts params f x k (scale * BarzilaiBorwein.Params.trialStep params αk))

#check (@_root_.BarzilaiBorwein.gradientDifference :
  {E : Type u} → [NormedAddCommGroup E] → (ℕ → E) → ℕ → E)

#check (@_root_.BarzilaiBorwein.Run.iterates :
  {E : Type u} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] → [CompleteSpace E] →
    BarzilaiBorwein.Run E → ℕ → E)

#check (@_root_.BarzilaiBorwein.Run.acceptedScale :
  {E : Type u} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] → [CompleteSpace E] →
    BarzilaiBorwein.Run E → ℕ → ℝ)

#check (@_root_.BarzilaiBorwein.Run.stepSize :
  {E : Type u} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] → [CompleteSpace E] →
    BarzilaiBorwein.Run E → ℕ → ℝ)

#check (@_root_.BarzilaiBorwein.Run.y :
  {E : Type u} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] → [CompleteSpace E] →
    BarzilaiBorwein.Run E → ℕ → E)

#check (@_root_.BarzilaiBorwein.Run.iterates_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) (k : ℕ),
    run.iterates k = run.x k)

#check (@_root_.BarzilaiBorwein.Run.acceptedScale_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) (k : ℕ),
    run.acceptedScale k =
      backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k)
        (run.shrinkFactors k).length)

#check (@_root_.BarzilaiBorwein.Run.stepSize_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) (k : ℕ),
    run.stepSize k =
      backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k) (run.shrinkFactors k).length *
        BarzilaiBorwein.Params.trialStep run.params (run.α k))

#check (@_root_.BarzilaiBorwein.Run.y_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) (k : ℕ),
    run.y k = run.g (k + 1) - run.g k)

#check (@_root_.BarzilaiBorwein.Run.gradient_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) (k : ℕ),
    gradient run.f (run.x k) = run.g k)

#check (@_root_.BarzilaiBorwein.Run.lineSearch_of_not_stopped :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) {k : ℕ} (_ : run.params.ε < ‖run.g k‖),
    IsBacktrackingLineSearchStep
      (BarzilaiBorwein.Params.acceptable run.params run.f run.x k (run.α k))
      (run.x k)
      ((BarzilaiBorwein.Params.trialStep run.params (run.α k)) •
        GradientDescent.direction run.f (run.x k))
      (backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k))
      (run.shrinkFactors k).length)

#check (@_root_.BarzilaiBorwein.Run.accepts_of_not_stopped :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) {k : ℕ} (_ : run.params.ε < ‖run.g k‖),
    BarzilaiBorwein.Params.accepts run.params run.f run.x k (run.stepSize k))

#check (@_root_.BarzilaiBorwein.Run.stepSize_pos_of_not_stopped :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) {k : ℕ} (_ : run.params.ε < ‖run.g k‖),
    0 < run.stepSize k)

#check (@_root_.BarzilaiBorwein.Run.not_accepts_of_lt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) {k : ℕ} (_ : run.params.ε < ‖run.g k‖)
    {m : ℕ} (_ : m < (run.shrinkFactors k).length),
    ¬ BarzilaiBorwein.Params.accepts run.params run.f run.x k
      (backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k) m *
        BarzilaiBorwein.Params.trialStep run.params (run.α k)))

#check (@_root_.BarzilaiBorwein.Run.nextPoint_eq_of_not_stopped :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) {k : ℕ} (_ : run.params.ε < ‖run.g k‖),
    run.x (k + 1) = GradientDescent.update run.f (run.stepSize k) (run.x k))

#check (@_root_.BarzilaiBorwein.Run.nextPoint_eq_sub_of_not_stopped :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) {k : ℕ} (_ : run.params.ε < ‖run.g k‖),
    run.x (k + 1) = run.x k - (run.stepSize k) • run.g k)

#check (@_root_.BarzilaiBorwein.Run.nextAlpha_denom_pos_of_not_stopped :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) {k : ℕ} (_ : run.params.ε < ‖run.g k‖),
    0 < run.stepSize k * inner ℝ (run.g k) (run.g k))

#check (@_root_.BarzilaiBorwein.Run.nextAlpha_eq_of_not_stopped :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (run : BarzilaiBorwein.Run E) {k : ℕ} (_ : run.params.ε < ‖run.g k‖),
    run.α (k + 1) = -(inner ℝ (run.g k) (run.y k)) /
      (run.stepSize k * inner ℝ (run.g k) (run.g k)))
