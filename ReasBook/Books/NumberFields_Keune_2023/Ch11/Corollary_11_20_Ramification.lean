/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Valuation.AlgebraInstances
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Valuation.Extension

@[expose] public section

noncomputable section

universe u v

namespace NumberField.LocalField

variable {F : Type u} {K E : Type v} [Field F] [Field K] [Field E]
variable [Algebra F K] [Algebra F E] [FiniteDimensional F K] [FiniteDimensional F E]
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

open Valuation

open scoped WithZero

def residueFieldCard (E : Type v) [Field E] (vE : Valuation E ℤᵐ⁰)
    [Finite (IsLocalRing.ResidueField vE.valuationSubring)] : ℕ :=
  Nat.card (IsLocalRing.ResidueField vE.valuationSubring)

def IsUnramifiedLocalExtension (vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰)
    [vF.HasExtension vE] [vF.Compatible] [vE.Compatible] : Prop :=
  ∀ q : Ideal vE.valuationSubring, q.IsPrime →
    q.LiesOver (IsLocalRing.maximalIdeal vF.valuationSubring) →
      (Ideal.ramificationIdx q vF.valuationSubring) = 1 ∧
        (Ideal.inertiaDeg q vF.valuationSubring) = Module.finrank F E

def IsUnramifiedAtPrimesOver (vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰)
    [vF.HasExtension vE] : Prop :=
  ∀ (q : Ideal vE.valuationSubring) [q.IsPrime],
    q.LiesOver (IsLocalRing.maximalIdeal vF.valuationSubring) →
      Algebra.IsUnramifiedAt vF.valuationSubring q

def IsCyclotomicOfResidueCard (_vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰)
    [Finite (IsLocalRing.ResidueField vE.valuationSubring)] : Prop :=
  IsCyclotomicExtension {residueFieldCard E vE - 1} F E

def IsUnramifiedOfResidueCard (vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰)
    [vF.HasExtension vE] [vF.Compatible] [vE.Compatible]
    [Finite (IsLocalRing.ResidueField vE.valuationSubring)] : Prop :=
  IsUnramifiedLocalExtension vF vE ∧ IsCyclotomicOfResidueCard vF vE

end NumberField.LocalField
