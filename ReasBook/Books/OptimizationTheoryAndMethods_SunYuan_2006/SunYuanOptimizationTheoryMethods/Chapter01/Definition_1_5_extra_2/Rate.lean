/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convergence.RRate
import Mathlib.Tactic.Recall

@[expose] public section

noncomputable section

open Filter

universe u

section ConvergenceRates

variable {E : Type u} [NormedAddCommGroup E]

#check @_root_.RRateOrder

namespace RRateOrder

#check @_root_.RRateOrder.instCoeOutReal

#check @_root_.RRateOrder.one

#check @_root_.RRateOrder.ofGtOne

#check @_root_.RRateOrder.two

instance : OfNat RRateOrder 1 := ⟨one⟩
instance : OfNat RRateOrder 2 := ⟨two⟩

#check @_root_.RRateOrder.eq_one_or_one_lt

recall _root_.RRateOrder.coe_one : ((1 : RRateOrder) : ℝ) = 1

recall _root_.RRateOrder.coe_two : ((2 : RRateOrder) : ℝ) = 2

end RRateOrder

#check @_root_.rRateExponent

#check @_root_.rRateExponent_eq

/-- For the textbook cases `p = 1` and `p > 1`, the `R`-rate exponents are positive. -/
private theorem rRateExponent_pos (p : RRateOrder) (k : ℕ) :
    0 < rRateExponent p k := by
  rw [rRateExponent_eq]
  split_ifs with hp
  · positivity
  · have hp' : 1 < (p : ℝ) := (RRateOrder.eq_one_or_one_lt p).resolve_left hp
    positivity

#check @_root_.rRateExponent_nonneg

#check @_root_.rRate

notation "R[" p "]" => rRate p

#check @_root_.rRate_eq_limsup

/-- Since the source defines `R_p` as an ordinary real limsup, `rRate` is already that real
limsup. -/
theorem rRate_eq_ofReal_limsup (p : RRateOrder) (x : ℕ → E) (xStar : E) :
    R[p] x xStar =
      Filter.limsup (fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent p k)) atTop := rfl

#check @_root_.rSuperlinearConvergenceTo

recall _root_.rSuperlinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rSuperlinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ R[1] x xStar = 0

#check @_root_.rSuperlinearConvergenceTo.tendsto

#check @_root_.rAtLeastLinearConvergenceTo

recall _root_.rAtLeastLinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rAtLeastLinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ R[1] x xStar < 1

#check @_root_.rLinearConvergenceTo

/-- The predicate `rLinearConvergenceTo` is proof-irrelevant. -/
instance rLinearConvergenceTo_subsingleton {x : ℕ → E} {xStar : E} :
    Subsingleton (rLinearConvergenceTo x xStar) := inferInstance

recall _root_.rLinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rLinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ 0 < R[1] x xStar ∧ R[1] x xStar < 1

#check @_root_.rLinearConvergenceTo.tendsto

#check @_root_.rSublinearConvergenceTo

/-- The predicate `rSublinearConvergenceTo` is proof-irrelevant. -/
instance rSublinearConvergenceTo_subsingleton {x : ℕ → E} {xStar : E} :
    Subsingleton (rSublinearConvergenceTo x xStar) := inferInstance

recall _root_.rSublinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rSublinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ R[1] x xStar = 1

#check @_root_.rSuperquadraticConvergenceTo

recall _root_.rSuperquadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rSuperquadraticConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ R[2] x xStar = 0

#check @_root_.rSuperquadraticConvergenceTo.tendsto

#check @_root_.rAtLeastQuadraticConvergenceTo

recall _root_.rAtLeastQuadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rAtLeastQuadraticConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ R[2] x xStar < 1

#check @_root_.rQuadraticConvergenceTo

/-- The predicate `rQuadraticConvergenceTo` is proof-irrelevant. -/
instance rQuadraticConvergenceTo_subsingleton {x : ℕ → E} {xStar : E} :
    Subsingleton (rQuadraticConvergenceTo x xStar) := inferInstance

recall _root_.rQuadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rQuadraticConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ 0 < R[2] x xStar ∧ R[2] x xStar < 1

#check @_root_.rQuadraticConvergenceTo.tendsto

#check @_root_.rSubquadraticConvergenceTo

/-- The predicate `rSubquadraticConvergenceTo` is proof-irrelevant. -/
instance rSubquadraticConvergenceTo_subsingleton {x : ℕ → E} {xStar : E} :
    Subsingleton (rSubquadraticConvergenceTo x xStar) := inferInstance

recall _root_.rSubquadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rSubquadraticConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ 1 ≤ R[2] x xStar

end ConvergenceRates
