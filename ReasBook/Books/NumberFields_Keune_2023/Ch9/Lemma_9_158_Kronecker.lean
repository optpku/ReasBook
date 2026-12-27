/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

@[expose] public section

noncomputable section

open scoped NumberTheorySymbols

def kroneckerFactorTwo (D : ℤ) (e : ℕ) : ℤ :=
  (if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1) ^ e

def kroneckerSign (D n : ℤ) : ℤ := if D < 0 ∧ n < 0 then -1 else 1

def kroneckerValue (D n : ℤ) : ℤ :=
  if n = 0 then if D.natAbs = 1 then 1 else 0 else
  kroneckerFactorTwo D (n.natAbs.factorization 2) *
    jacobiSym D (n.natAbs / 2 ^ n.natAbs.factorization 2) * kroneckerSign D n

end
