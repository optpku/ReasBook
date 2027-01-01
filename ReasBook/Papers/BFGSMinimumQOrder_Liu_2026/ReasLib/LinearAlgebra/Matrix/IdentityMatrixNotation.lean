/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
Original tool credit: Quokka (identity notation).
Formalization tool: Quokka.
-/

module

/-!
# Identity matrices indexed by Fin

Defines the identity matrix on Fin n using only scalar literals zero and one.
-/

public section

/-- The square matrix indexed by Fin n with one on the diagonal and zero elsewhere. -/
def Matrix.identity {α : Type u} [OfNat α 0] [OfNat α 1] {n : Nat} : Fin n → Fin n → α :=
  fun i j => if i = j then 1 else 0
