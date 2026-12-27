/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_123_Product
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Squarefree.Basic
public import NumberFields_Keune_2023.ReasLib.Analysis.Real.SignCorrection
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import NumberFields_Keune_2023.Ch9.Proposition_9_123_CharacterPairs

@[expose] public section
noncomputable section
namespace Kronecker

def IsQuadraticCharacterOf (m : ℤ) {L : ℕ} [NeZero L]
    (δ : DirichletCharacter ℂ L) : Prop :=
  δ.IsQuadratic ∧ δ.IsPrimitive ∧ L = (quadraticDiscriminant m).natAbs ∧
    ∀ n : ℕ, Odd n → δ n = (jacobiSym m n : ℂ)

theorem isQuadraticCharacterOf_iff {m : ℤ} {L : ℕ} [NeZero L]
    (δ : DirichletCharacter ℂ L) :
    IsQuadraticCharacterOf m δ ↔
      δ.IsQuadratic ∧ δ.IsPrimitive ∧ L = (quadraticDiscriminant m).natAbs ∧
        ∀ n : ℕ, Odd n → δ n = (jacobiSym m n : ℂ) := Iff.rfl

theorem IsQuadraticCharacterOf.isQuadraticCharacter {m : ℤ} {L : ℕ} [NeZero L]
    {δ : DirichletCharacter ℂ L} (h : IsQuadraticCharacterOf m δ) :
    δ.IsQuadratic := h.1

theorem IsQuadraticCharacterOf.level {m : ℤ} {L : ℕ} [NeZero L]
    {δ : DirichletCharacter ℂ L} (h : IsQuadraticCharacterOf m δ) :
    L = (quadraticDiscriminant m).natAbs := h.2.2.1

theorem gaussSum_mul_eq_signCorrection {m₁ m₂ : ℤ} {L₁ L₂ : ℕ}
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
  by
    rw [hmul]
    exact NFCRT.gauss_product hχ₁.level hχ₂.level hcop χ₁ χ₂ hχ₁.2.2.2 hχ₂.2.2.2

theorem gaussSum_mul_eq_signCorrection_of_conductor {m₁ m₂ : ℤ} {L₁ L₂ : ℕ}
    [NeZero L₁] [NeZero L₂] [NeZero (Nat.lcm L₁ L₂)]
    (χ₁ : DirichletCharacter ℂ L₁) (χ₂ : DirichletCharacter ℂ L₂)
    (hm₁ : Squarefree m₁) (hm₂ : Squarefree m₂) (hm₁' : m₁ ≠ 1) (hm₂' : m₂ ≠ 1)
    (hcop : IsCoprime (quadraticDiscriminant m₁) (quadraticDiscriminant m₂))
    (hχ₁ : IsQuadraticCharacterOf m₁ χ₁) (hχ₂ : IsQuadraticCharacterOf m₂ χ₂)
    (hlcm : Nat.lcm L₁ L₂ = (quadraticDiscriminant (m₁ * m₂)).natAbs) :
    gaussSum χ₁ ZMod.stdAddChar * gaussSum χ₂ ZMod.stdAddChar =
      Real.signCorrection (m₁ : ℝ) (m₂ : ℝ) *
        gaussSum (χ₁.mul χ₂) ZMod.stdAddChar :=
  NFCRT.gauss_product hχ₁.level hχ₂.level hcop χ₁ χ₂ hχ₁.2.2.2 hχ₂.2.2.2

end Kronecker

end

end
