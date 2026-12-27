/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

@[expose] public section

namespace ArithmeticFunction

variable {R : Type*}

def IsMultiplicativeOfCoprime [MonoidWithZero R] (a : ArithmeticFunction R) : Prop :=
  ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → m.Coprime n → a (m * n) = a m * a n

def IsCompletelyMultiplicative [MonoidWithZero R] (a : ArithmeticFunction R) : Prop :=
  ∀ m n : ℕ, a (m * n) = a m * a n

end ArithmeticFunction
