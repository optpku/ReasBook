/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

universe u

variable {K : Type u} [Field K]

class IsNumberRing (R : Subalgebra ℤ K) : Prop where
  /-- The field of fractions of the number ring `R` is the ambient number field `K`. -/
  isFractionRing : IsFractionRing R K
  /-- The number ring `R` is a finitely generated `ℤ`-module, i.e. a lattice in the
  `ℚ`-vector space `K`. -/
  finite : Module.Finite ℤ R

attribute [instance] IsNumberRing.isFractionRing IsNumberRing.finite

/-- The defining conditions of a number ring of `K`, exposed together: `R` is a number ring of `K`
if and only if its field of fractions is `K` and it is a finitely generated `ℤ`-module. -/
theorem isNumberRing_iff (R : Subalgebra ℤ K) :
    IsNumberRing R ↔ IsFractionRing R K ∧ Module.Finite ℤ R :=
  ⟨fun h => ⟨h.isFractionRing, h.finite⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

instance instIsNumberRingIntegralClosure [NumberField K] : IsNumberRing (integralClosure ℤ K) where
  isFractionRing := inferInstanceAs (IsFractionRing (NumberField.RingOfIntegers K) K)
  finite := inferInstanceAs (Module.Finite ℤ (NumberField.RingOfIntegers K))
