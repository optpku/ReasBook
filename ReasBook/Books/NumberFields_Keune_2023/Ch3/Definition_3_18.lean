/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

def IsQuadraticResidue (p : ℕ) (a : ℤ) : Prop := (a : ZMod p) ≠ 0 ∧ IsSquare (a : ZMod p)

def IsQuadraticNonresidue (p : ℕ) (a : ℤ) : Prop := (a : ZMod p) ≠ 0 ∧ ¬ IsSquare (a : ZMod p)
