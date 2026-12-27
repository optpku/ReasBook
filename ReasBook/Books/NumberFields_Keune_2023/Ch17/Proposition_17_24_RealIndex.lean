/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Herbrand
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

section RealIndex

variable (F : Type u) [Field F] (E : Type u) [Field E] [ValuativeRel E] [Algebra F E]

def ramificationGroupAt (x : ℝ) : Subgroup Gal(E/F) :=
  if x ≤ -1 then ⊤ else ramificationFiltration F E ⌈x⌉

def ramificationOrderRatio (x : ℝ) : ℝ :=
  (Nat.card (ramificationGroupAt F E x) : ℝ) / (Nat.card (ramificationFiltration F E 0) : ℝ)

end RealIndex

end Ramification

end NumberField
