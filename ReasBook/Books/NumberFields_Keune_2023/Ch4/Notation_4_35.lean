/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

noncomputable section

open Polynomial

namespace Complex

def IsQuadraticNumber (γ : ℂ) : Prop :=
  (minpoly ℚ γ).natDegree = 2

noncomputable def quadraticDiscScale (γ : ℂ) : ℤ :=
  (((minpoly ℚ γ).coeff 1).den.lcm ((minpoly ℚ γ).coeff 0).den : ℤ)

noncomputable def quadraticDiscCoeff (γ : ℂ) (n : ℕ) : ℤ :=
  ((quadraticDiscScale γ : ℚ) * (minpoly ℚ γ).coeff n).num

noncomputable def quadraticNumberDisc (γ : ℂ) : ℤ :=
  discrim (quadraticDiscScale γ) (quadraticDiscCoeff γ 1) (quadraticDiscCoeff γ 0)

end Complex

namespace RealQuadratic

noncomputable def discScale (γ : ℝ) : ℤ :=
  (((minpoly ℚ γ).coeff 1).den.lcm ((minpoly ℚ γ).coeff 0).den : ℤ)

noncomputable def discCoeff (γ : ℝ) (n : ℕ) : ℤ :=
  ((discScale γ : ℚ) * (minpoly ℚ γ).coeff n).num

noncomputable def disc (γ : ℝ) : ℤ :=
  discrim (discScale γ) (discCoeff γ 1) (discCoeff γ 0)

end RealQuadratic
