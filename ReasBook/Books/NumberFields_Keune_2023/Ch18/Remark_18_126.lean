/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Theorem_18_122
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public noncomputable section

open scoped BigOperators

universe u

namespace NumberField

def artinCharacterRepresentation {G : Type*} [Group G] (χ : G →* ℂˣ) :
    Representation ℂ G ℂ where
  toFun g := (χ g : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

end NumberField
