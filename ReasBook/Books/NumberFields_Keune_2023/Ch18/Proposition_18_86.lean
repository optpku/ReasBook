/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_86_Residues
public import NumberFields_Keune_2023.Ch18.Proposition_18_86_ClassNumberRegulator
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-! # Proposition 18.52 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

open InfinitePlace Units
open scoped Real

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [FiniteDimensional K L]

theorem classNumberRegulator_mul_pow_eq_fixedField [IsGalois K L] (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hnonab : ¬ IsMulCommutative (Gal(L/K)))
    (hcard : Nat.card (Gal(L/K)) = p * q) (C D : Subgroup (Gal(L/K))) (hC : Nat.card C = p)
    (hD : Nat.card D = q) (hCnormal : C.Normal) :
    classNumberRegulator L * classNumberRegulator K ^ q =
      classNumberRegulator (IntermediateField.fixedField C) *
        classNumberRegulator (IntermediateField.fixedField D) ^ q :=
  ClassRelation.meta_result p q hp hq hnonab hcard C D hC hD hCnormal

end NumberField
