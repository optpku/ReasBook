/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Ch15

open Asymptotics Filter

/-- The logarithm of a parameter of size `exp[(log n)^(1/2 + o(1))]`
is a power of `log n` with exponent tending to one half. -/
def IsSubexponentialParameter (a : ℕ → ℝ) : Prop :=
  ∃ eps : ℕ → ℝ,
    eps =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, 1 < a n ∧
        Real.log (a n) = Real.rpow (Real.log (n : ℝ)) (1 / 2 + eps n)

theorem isSubexponentialParameter_iff (a : ℕ → ℝ) :
    IsSubexponentialParameter a ↔
      ∃ eps : ℕ → ℝ,
        eps =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
          ∀ᶠ n in atTop, 1 < a n ∧
            Real.log (a n) = Real.rpow (Real.log (n : ℝ)) (1 / 2 + eps n) := Iff.rfl

theorem IsSubexponentialParameter.err_spec {a : ℕ → ℝ} (h : IsSubexponentialParameter a) :
    ∃ eps : ℕ → ℝ,
      eps =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
        ∀ᶠ n in atTop, 1 < a n ∧
          Real.log (a n) = Real.rpow (Real.log (n : ℝ)) (1 / 2 + eps n) := h

theorem isSubexponentialParameter_congr {a b : ℕ → ℝ} (hab : ∀ n, a n = b n) :
    IsSubexponentialParameter a ↔ IsSubexponentialParameter b :=
  (congrArg IsSubexponentialParameter (funext hab)).to_iff

/-- Both the smoothness and sieving parameters have the prescribed growth. -/
def SubexponentialParameterAssumption (y z : ℕ → ℝ) : Prop :=
  IsSubexponentialParameter y ∧ IsSubexponentialParameter z

theorem subexponentialParameterAssumption_iff (y z : ℕ → ℝ) :
    SubexponentialParameterAssumption y z ↔
      IsSubexponentialParameter y ∧ IsSubexponentialParameter z := Iff.rfl

theorem subexponentialParameterAssumption_left {y z : ℕ → ℝ}
    (h : SubexponentialParameterAssumption y z) : IsSubexponentialParameter y := h.1

theorem subexponentialParameterAssumption_right {y z : ℕ → ℝ}
    (h : SubexponentialParameterAssumption y z) : IsSubexponentialParameter z := h.2

end Ch15
