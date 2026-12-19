/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.InexactNewton

open Filter Asymptotics

section InexactNewtonMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_6_extra_2.lean
Chapter03 Algorithm 3.6-extra-2 describes an inexact Newton run with four given sequences
of iterates, steps, residuals, and forcing terms. The sequence predicate records the derivative,
linear-system, residual-bound, and update conditions.
-/
#check (_root_.IsInexactNewtonSequence : (E → E) → (ℕ → E) → (ℕ → E) → (ℕ → E) →
  (ℕ → ℝ) → Prop)

#check (_root_.isInexactNewtonSequence_iff :
  ∀ (F : E → E) (x s r : ℕ → E) (ηSeq : ℕ → ℝ),
    IsInexactNewtonSequence F x s r ηSeq ↔
      (∀ k : ℕ, HasFDerivAt F (fderiv ℝ F (x k)) (x k)) ∧
        (∀ k : ℕ, fderiv ℝ F (x k) (s k) = -F (x k) + r k) ∧
        (∀ k : ℕ, ‖r k‖ ≤ ηSeq k * ‖F (x k)‖) ∧
        (∀ k : ℕ, x (k + 1) = x k + s k))

#check (_root_.IsInexactNewtonSequence.spec :
  ∀ {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ},
    IsInexactNewtonSequence F x s r ηSeq →
      (∀ k : ℕ, HasFDerivAt F (fderiv ℝ F (x k)) (x k)) ∧
        (∀ k : ℕ, fderiv ℝ F (x k) (s k) = -F (x k) + r k) ∧
        (∀ k : ℕ, ‖r k‖ ≤ ηSeq k * ‖F (x k)‖) ∧
        (∀ k : ℕ, x (k + 1) = x k + s k))

#check (_root_.IsInexactNewtonSequence.hasFDerivAt :
  ∀ {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ},
    IsInexactNewtonSequence F x s r ηSeq → ∀ k : ℕ,
      HasFDerivAt F (fderiv ℝ F (x k)) (x k))

#check (_root_.IsInexactNewtonSequence.linearSystem :
  ∀ {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ},
    IsInexactNewtonSequence F x s r ηSeq → ∀ k : ℕ,
      fderiv ℝ F (x k) (s k) = -F (x k) + r k)

#check (_root_.IsInexactNewtonSequence.residualBound :
  ∀ {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ},
    IsInexactNewtonSequence F x s r ηSeq → ∀ k : ℕ,
      ‖r k‖ ≤ ηSeq k * ‖F (x k)‖)

#check (_root_.IsInexactNewtonSequence.residual_isBigO :
  ∀ {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ},
    IsInexactNewtonSequence F x s r ηSeq → (∀ k : ℕ, 0 ≤ ηSeq k) →
      (fun k ↦ ‖r k‖) =O[atTop] (fun k ↦ ηSeq k * ‖F (x k)‖))

#check (_root_.IsInexactNewtonSequence.update :
  ∀ {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ},
    IsInexactNewtonSequence F x s r ηSeq → ∀ k : ℕ,
      x (k + 1) = x k + s k)

#check (_root_.IsInexactNewtonSequence.residual_eq :
  ∀ {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ},
    IsInexactNewtonSequence F x s r ηSeq → ∀ k : ℕ,
      r k = fderiv ℝ F (x k) (s k) + F (x k))

end InexactNewtonMethod
