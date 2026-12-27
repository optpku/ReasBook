/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import NumberFields_Keune_2023.Ch9.Proposition_9_87_Kronecker

@[expose] public section

noncomputable section

namespace Kronecker

def quadraticCharacterWithCoprimeDiscriminant (m₁ m₂ : ℤ) (L₁ L₂ : ℕ)
    [NeZero L₁] [NeZero L₂] [NeZero (Nat.lcm L₁ L₂)]
    (χ₁ : DirichletCharacter ℂ L₁) (χ₂ : DirichletCharacter ℂ L₂)
    (χ₁₂ : DirichletCharacter ℂ (Nat.lcm L₁ L₂)) : Prop :=
  Squarefree m₁ ∧ Squarefree m₂ ∧ m₁ ≠ 1 ∧ m₂ ≠ 1 ∧
    IsCoprime (quadraticDiscriminant m₁) (quadraticDiscriminant m₂) ∧
    L₁ = (quadraticDiscriminant m₁).natAbs ∧ L₂ = (quadraticDiscriminant m₂).natAbs ∧
    quadraticCharacter m₁ χ₁ ∧ quadraticCharacter m₂ χ₂ ∧
    quadraticCharacter (m₁ * m₂) χ₁₂ ∧ χ₁₂ = χ₁.mul χ₂

end Kronecker

end

end
