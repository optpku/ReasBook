/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic

@[expose] public section

noncomputable section

open scoped DirectSum

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

abbrev ReciprocityPlace (K : Type u) [Field K] [NumberField K] : Type u :=
  FinitePlace K ⊕ {w : InfinitePlace K // w.IsReal}

def localUnitRoots (K : Type u) [Field K] [NumberField K] : ReciprocityPlace K → Type u
  | Sum.inl v => CommGroup.torsion ((FinitePlace.maximalIdeal v).adicCompletion K)ˣ
  | Sum.inr _ => CommGroup.torsion (ULift.{u} ℝˣ)

instance localUnitRoots.instCommGroup (v : ReciprocityPlace K) : CommGroup (localUnitRoots K v) := by
  rcases v with w | w
  · change CommGroup (CommGroup.torsion ((FinitePlace.maximalIdeal w).adicCompletion K)ˣ)
    infer_instance
  · change CommGroup (CommGroup.torsion (ULift.{u} ℝˣ))
    infer_instance

instance localUnitRoots.instAddCommGroup (v : ReciprocityPlace K) :
    AddCommGroup (Additive (localUnitRoots K v)) := inferInstance

abbrev localReciprocityGroup (K : Type u) [Field K] [NumberField K] : Type u :=
  ⨁ v : ReciprocityPlace K, Additive (localUnitRoots K v)

abbrev IsReciprocityExact {K₂ : Type u} [CommGroup K₂]
    (δ : Additive K₂ →+ localReciprocityGroup K)
    (ρ : localReciprocityGroup K → NumberField.Units.torsion K) : Prop :=
  Function.MulExact δ ρ ∧ Function.Surjective ρ

end NumberField
