/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public section

noncomputable section

universe u

namespace DirichletCharacter

variable {R : Type u} [CommMonoidWithZero R] {n : ℕ}

structure Primitive (R : Type u) [CommMonoidWithZero R] where

  level : ℕ

  char : DirichletCharacter R level

  isPrimitive : char.IsPrimitive

  level_ne_zero : level ≠ 0

namespace Primitive

def ofCharacter [NeZero n] (χ : DirichletCharacter R n) : Primitive R :=
  ⟨χ.conductor, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, χ.conductor_ne_zero⟩

def mul (χ ψ : Primitive R) : Primitive R :=
  ⟨(χ.char.mul ψ.char).conductor, (χ.char.mul ψ.char).primitiveCharacter,
    (χ.char.mul ψ.char).primitiveCharacter_isPrimitive,
    fun h ↦ Nat.lcm_ne_zero χ.level_ne_zero ψ.level_ne_zero
      (conductor_eq_zero_iff_level_eq_zero.mp h)⟩

def one (R : Type u) [CommMonoidWithZero R] : Primitive R :=
  ⟨1, 1, isPrimitive_one_level_one, one_ne_zero⟩

end Primitive

end DirichletCharacter

end
