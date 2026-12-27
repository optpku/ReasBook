/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Squarefree.Basic
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import NumberFields_Keune_2023.ReasLib.Analysis.Real.SignCorrection
public import NumberFields_Keune_2023.Ch9.Proposition_9_87_Kronecker
public import NumberFields_Keune_2023.Ch9.Proposition_9_123_GaussSum

/-! # Proposition 9.67 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace Kronecker

theorem quadraticGaussSum_mul_eq_signCorrection {m₁ m₂ : ℤ} {L₁ L₂ : ℕ}
    [NeZero L₁] [NeZero L₂] [NeZero (Nat.lcm L₁ L₂)]
    (χ₁ : DirichletCharacter ℂ L₁) (χ₂ : DirichletCharacter ℂ L₂)
    (χ₁₂ : DirichletCharacter ℂ (Nat.lcm L₁ L₂))
    (hm₁ : Squarefree m₁) (hm₂ : Squarefree m₂) (hm₁' : m₁ ≠ 1) (hm₂' : m₂ ≠ 1)
    (hcop : IsCoprime (quadraticDiscriminant m₁) (quadraticDiscriminant m₂))
    (hχ₁ : IsQuadraticCharacterOf m₁ χ₁) (hχ₂ : IsQuadraticCharacterOf m₂ χ₂)
    (hχ₁₂ : IsQuadraticCharacterOf (m₁ * m₂) χ₁₂)
    (hlcm : Nat.lcm L₁ L₂ = (quadraticDiscriminant (m₁ * m₂)).natAbs)
    (hmul : χ₁₂ = χ₁.mul χ₂) :
    gaussSum χ₁ ZMod.stdAddChar * gaussSum χ₂ ZMod.stdAddChar =
      Real.signCorrection (m₁ : ℝ) (m₂ : ℝ) * gaussSum χ₁₂ ZMod.stdAddChar :=
  gaussSum_mul_eq_signCorrection χ₁ χ₂ χ₁₂ hm₁ hm₂ hm₁' hm₂' hcop hχ₁ hχ₂ hχ₁₂ hlcm hmul

end Kronecker

end
