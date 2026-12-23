/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Gradient.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_1_extra_1

import ReasLib.Optimization.Algorithms.GradientDescent.BarzilaiBorwein

universe u

-- Domain sampling for this file:
-- * Chapter 2 already owns the genuine line-search notion `IsLineSearchStep`
-- * Chapter 3 already owns the canonical steepest-descent direction and update through
--   `steepestDescentDirection` and `steepestDescentStep`
-- * `Algorithm_3_1_1.lean` already places the Chapter 3 steepest-descent method on the
--   canonical real-Hilbert-space owner layer, so this file should reuse that ambient level
-- * the source-facing primitive data here are the iterate, gradient, and step-size sequences;
--   the search direction is derived from the chapter owner `steepestDescentDirection`, while the
--   later Barzilai-Borwein steplength rule is recorded by the two textbook quotient predicates
--   with their admissible denominator conditions

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_1_8.lean
A Barzilai–Borwein gradient-method run uses the first or second spectral step-size rule
at each later stage above the stopping tolerance. BB1 is formula (3.1.29) and BB2 is
formula (3.1.30), each with its nonzero-denominator condition.
-/
#check (_root_.GradientDescent.BarzilaiBorwein :
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E], Type u)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

#check (_root_.GradientDescent.IsBarzilaiBorweinStepSize1 : E → E → E → E → ℝ → Prop)
#check (_root_.GradientDescent.IsBarzilaiBorweinStepSize2 : E → E → E → E → ℝ → Prop)
#check (_root_.GradientDescent.IsBarzilaiBorweinStepSize : E → E → E → E → ℝ → Prop)

variable [CompleteSpace E]

#check (_root_.GradientDescent.BarzilaiBorwein.mk :
  ∀ (f : E → ℝ) (x0 : E) (ε : ℝ) (x g : ℕ → E) (α : ℕ → ℝ),
    x 0 = x0 →
    0 < ε →
    (∀ k : ℕ, HasGradientAt f (g k) (x k)) →
    (ε < ‖g 0‖ → IsLineSearchStep f (x 0) (steepestDescentDirection f (x 0)) (α 0)) →
    (ε < ‖g 0‖ → x 1 = steepestDescentStep f (x 0) (α 0)) →
    (∀ k : ℕ, ε < ‖g (k + 1)‖ →
      GradientDescent.IsBarzilaiBorweinStepSize (x (k + 1)) (x k) (g (k + 1)) (g k)
        (α (k + 1))) →
    (∀ k : ℕ, ε < ‖g (k + 1)‖ →
      x (k + 2) = steepestDescentStep f (x (k + 1)) (α (k + 1))) →
    GradientDescent.BarzilaiBorwein E)

#check (_root_.GradientDescent.BarzilaiBorwein.iterates :
  GradientDescent.BarzilaiBorwein E → ℕ → E)

#check (_root_.GradientDescent.BarzilaiBorwein.iterates_apply :
  ∀ (run : GradientDescent.BarzilaiBorwein E) (k : ℕ), run.iterates k = run.x k)

#check (_root_.GradientDescent.BarzilaiBorwein.gradient_eq :
  ∀ (run : GradientDescent.BarzilaiBorwein E) (k : ℕ), gradient run.f (run.x k) = run.g k)

#check (_root_.GradientDescent.BarzilaiBorwein.initialStep :
  ∀ (run : GradientDescent.BarzilaiBorwein E), run.ε < ‖run.g 0‖ →
    IsLineSearchStep run.f (run.x 0) (steepestDescentDirection run.f (run.x 0)) (run.α 0) ∧
      run.x 1 = steepestDescentStep run.f (run.x 0) (run.α 0))

#check (_root_.GradientDescent.BarzilaiBorwein.laterStep :
  ∀ (run : GradientDescent.BarzilaiBorwein E) (k : ℕ), run.ε < ‖run.g (k + 1)‖ →
    GradientDescent.IsBarzilaiBorweinStepSize (run.x (k + 1)) (run.x k) (run.g (k + 1))
        (run.g k) (run.α (k + 1)) ∧
      run.x (k + 2) = steepestDescentStep run.f (run.x (k + 1)) (run.α (k + 1)))

end
