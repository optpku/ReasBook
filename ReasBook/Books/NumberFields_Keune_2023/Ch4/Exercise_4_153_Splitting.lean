/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia

@[expose] public section

noncomputable section

universe u v w

namespace Ideal

variable {R : Type u} {K : Type v} {L : Type w} [CommRing R] [Field K] [Field L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

noncomputable def IsInert (p : Ideal R) (K' : IntermediateField K L) : Prop :=
  ∀ 𝔭 ∈ p.primesOver (integralClosure R K'),
    𝔭.ramificationIdx R = 1 ∧ 𝔭.inertiaDeg R = Module.finrank K K'

noncomputable def IsRamified (p : Ideal R) (K' : IntermediateField K L) : Prop :=
  ∃ 𝔭 ∈ p.primesOver (integralClosure R K'), 𝔭.ramificationIdx R ≠ 1

end Ideal
