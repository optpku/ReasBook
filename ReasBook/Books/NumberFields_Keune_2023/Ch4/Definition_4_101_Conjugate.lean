/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

noncomputable section

open Polynomial

namespace RealQuadratic

def IsQuadratic (γ : ℝ) : Prop := (minpoly ℚ γ).natDegree = 2

noncomputable def conj (γ : ℝ) : ℝ := -((minpoly ℚ γ).coeff 1 : ℝ) - γ

end RealQuadratic
