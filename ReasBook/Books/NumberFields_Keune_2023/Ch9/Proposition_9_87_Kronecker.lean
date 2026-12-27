/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import NumberFields_Keune_2023.Ch9.Lemma_9_158_Kronecker

@[expose] public section

noncomputable section

open scoped NumberTheorySymbols

namespace Kronecker

structure quadraticCharacter {L : ℕ} [NeZero L] (m : ℤ) (δ : DirichletCharacter ℂ L) : Prop where

  isQuadratic : δ.IsQuadratic

  isPrimitive : δ.IsPrimitive

  odd : δ.Odd

theorem quadraticCharacter.quadratic {L : ℕ} [NeZero L] {m : ℤ} {δ : DirichletCharacter ℂ L}
    (h : quadraticCharacter m δ) : δ.IsQuadratic := h.isQuadratic

theorem quadraticCharacter.primitive {L : ℕ} [NeZero L] {m : ℤ} {δ : DirichletCharacter ℂ L}
    (h : quadraticCharacter m δ) : δ.IsPrimitive := h.isPrimitive

theorem quadraticCharacter.odd_apply_neg_one {L : ℕ} [NeZero L] {m : ℤ}
    {δ : DirichletCharacter ℂ L} (h : quadraticCharacter m δ) : δ.Odd := h.odd

end Kronecker

end
