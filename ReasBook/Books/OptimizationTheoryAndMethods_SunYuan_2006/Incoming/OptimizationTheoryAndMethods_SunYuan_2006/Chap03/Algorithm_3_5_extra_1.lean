/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import ReasLib.Optimization.Algorithms.NegativeCurvatureArc

open scoped Gradient InnerProduct

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_5_extra_1.lean
For γ, ρ ∈ (0, 1), the negative-curvature direction method starts at x₀ and
keeps all iterates in D. At each index admitting a descent pair it uses the
recorded pair and the smallest nonnegative exponent satisfying (3.5.45).
Equation (3.5.46) sets the next iterate to the corresponding trial point.
Where there is no descent pair, the method stops.
-/
#check (_root_.NegativeCurvatureArc.IsSequenceOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    Set E → (E → ℝ) → ℝ → ℝ → E → (ℕ → E) → (ℕ → E) → (ℕ → E) → (ℕ → ℕ) → Prop)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- The trial arc is xₖ(α) = xₖ + α • sₖ + α² • dₖ. -/
#check (_root_.NegativeCurvatureArc.trialPoint : E → E → E → ℝ → E)
#check (_root_.NegativeCurvatureArc.trialPoint_apply :
  ∀ (x s d : E) (α : ℝ),
    NegativeCurvatureArc.trialPoint x s d α = x + α • s + (α ^ (2 : ℕ)) • d)

/- The sufficient-decrease test (3.5.45) is evaluated on the arc at α = γ ^ i.
The first accepted index is the smallest nonnegative integer passing this test. -/
#check (_root_.NegativeCurvatureArc.Accepts : (E → ℝ) → E → E → E → ℝ → ℝ → ℕ → Prop)
#check (_root_.NegativeCurvatureArc.accepts_iff :
  ∀ (f : E → ℝ) (x s d : E) (γ ρ : ℝ) (i : ℕ),
    NegativeCurvatureArc.Accepts f x s d γ ρ i ↔
      f (NegativeCurvatureArc.trialPoint x s d (γ ^ i)) - f x ≤
        ρ * ((γ ^ i) * inner ℝ s (gradient f x) +
          (1 / 2 : ℝ) * (γ ^ (4 * i)) * hessianQuadraticAt f x d))
#check (_root_.NegativeCurvatureArc.IsFirstAcceptedIndex :
  (E → ℝ) → E → E → E → ℝ → ℝ → ℕ → Prop)
#check (_root_.NegativeCurvatureArc.isFirstAcceptedIndex_iff_isLeast :
  ∀ (f : E → ℝ) (x s d : E) (γ ρ : ℝ) (m : ℕ),
    NegativeCurvatureArc.IsFirstAcceptedIndex f x s d γ ρ m ↔
      IsLeast {i : ℕ | NegativeCurvatureArc.Accepts f x s d γ ρ i} m)

#check (_root_.NegativeCurvatureArc.StopsAt : (E → ℝ) → (ℕ → E) → ℕ → Prop)
#check (_root_.NegativeCurvatureArc.ContinuesAt :
  (E → ℝ) → (ℕ → E) → (ℕ → E) → (ℕ → E) → (ℕ → ℕ) → ℝ → ℝ → ℕ → Prop)

/- A terminating run packages the trajectory and an index where it stops. Its
iterate function and stored sequence certificate are available as projections. -/
#check (_root_.NegativeCurvatureArc.RunOn : Set E → (E → ℝ) → Type u)
#check (_root_.NegativeCurvatureArc.RunOn.iterates :
  ∀ {D : Set E} {f : E → ℝ}, NegativeCurvatureArc.RunOn D f → ℕ → E)
#check (_root_.NegativeCurvatureArc.RunOn.iterates_apply :
  ∀ {D : Set E} {f : E → ℝ} (A : NegativeCurvatureArc.RunOn D f) (k : ℕ),
    A.iterates k = A.x k)
#check (_root_.NegativeCurvatureArc.RunOn.toSequence :
  ∀ {D : Set E} {f : E → ℝ} (A : NegativeCurvatureArc.RunOn D f),
    NegativeCurvatureArc.IsSequenceOn D f A.γ A.ρ A.x0 A.x A.s A.d A.acceptedIndex)
#check (_root_.NegativeCurvatureArc.RunOn.terminal :
  ∀ {D : Set E} {f : E → ℝ} (A : NegativeCurvatureArc.RunOn D f),
    NegativeCurvatureArc.StopsAt f A.x A.terminalIndex)

/- A descent pair at x k triggers continuation with the recorded directions.
The recorded exponent is the first to satisfy (3.5.45), and (3.5.46) gives
the successor iterate. -/
#check (_root_.NegativeCurvatureArc.IsSequenceOn.continuesAt :
  ∀ {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E} {acceptedIndex : ℕ → ℕ},
    NegativeCurvatureArc.IsSequenceOn D f γ ρ x0 x s d acceptedIndex →
    ∀ k : ℕ, (∃ s' d' : E, IsDescentPairAt f (x k) s' d') →
      NegativeCurvatureArc.ContinuesAt f x s d acceptedIndex γ ρ k)
#check (_root_.NegativeCurvatureArc.IsSequenceOn.acceptedIndex_isFirst :
  ∀ {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E} {acceptedIndex : ℕ → ℕ},
    NegativeCurvatureArc.IsSequenceOn D f γ ρ x0 x s d acceptedIndex →
    ∀ k : ℕ, (∃ s' d' : E, IsDescentPairAt f (x k) s' d') →
      NegativeCurvatureArc.IsFirstAcceptedIndex f (x k) (s k) (d k) γ ρ (acceptedIndex k))
#check (_root_.NegativeCurvatureArc.IsSequenceOn.accepts_acceptedIndex :
  ∀ {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E} {acceptedIndex : ℕ → ℕ},
    NegativeCurvatureArc.IsSequenceOn D f γ ρ x0 x s d acceptedIndex →
    ∀ k : ℕ, (∃ s' d' : E, IsDescentPairAt f (x k) s' d') →
      NegativeCurvatureArc.Accepts f (x k) (s k) (d k) γ ρ (acceptedIndex k))
#check (_root_.NegativeCurvatureArc.IsSequenceOn.next_eq :
  ∀ {D : Set E} {f : E → ℝ} {γ ρ : ℝ} {x0 : E} {x s d : ℕ → E} {acceptedIndex : ℕ → ℕ},
    NegativeCurvatureArc.IsSequenceOn D f γ ρ x0 x s d acceptedIndex →
    ∀ k : ℕ, (∃ s' d' : E, IsDescentPairAt f (x k) s' d') →
      x (k + 1) = NegativeCurvatureArc.trialPoint (x k) (s k) (d k) (γ ^ acceptedIndex k))

variable (f : E → ℝ) (x : ℕ → E) (k : ℕ)
  (hHessian : DifferentiableAt ℝ (gradient f) (x k))

/- The stopping rule is the Chapter 3 criterion that x k is stationary and its
Hessian is positive semidefinite, under differentiability of the gradient at x k. -/
#check (_root_.not_exists_descentPairAt_iff f (x k) hHessian :
  NegativeCurvatureArc.StopsAt f x k ↔
    gradient f (x k) = 0 ∧ HasPositiveSemidefiniteHessianAt f (x k))

end
