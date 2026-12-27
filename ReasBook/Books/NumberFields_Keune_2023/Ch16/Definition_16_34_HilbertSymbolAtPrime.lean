/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_35_HilbertSymbol
public import NumberFields_Keune_2023.Ch16.Proposition_16_55_Reciprocity
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

abbrev adicCompletionAt (v : FinitePlace K) : Type u :=
  (FinitePlace.maximalIdeal v).adicCompletion K

theorem adicCompletionAt_def (v : FinitePlace K) :
    adicCompletionAt v = (FinitePlace.maximalIdeal v).adicCompletion K := rfl

noncomputable def adicCompletionAt.embedding (v : FinitePlace K) :
    K →+* adicCompletionAt v :=
  FinitePlace.embedding (FinitePlace.maximalIdeal v)

theorem adicCompletionAt.embedding_apply (v : FinitePlace K) (x : K) :
    adicCompletionAt.embedding v x = FinitePlace.embedding (FinitePlace.maximalIdeal v) x := rfl

noncomputable def adicCompletionAt.embeddedUnit (v : FinitePlace K) :
    Kˣ →* (adicCompletionAt v)ˣ :=
  Units.map (adicCompletionAt.embedding v)

theorem adicCompletionAt.embeddedUnit_apply (v : FinitePlace K) (a : Kˣ) :
    adicCompletionAt.embeddedUnit v a = Units.map (adicCompletionAt.embedding v) a := rfl

structure HilbertSymbolAtPrime (K : Type u) [Field K] [NumberField K] (E : Type u) [Field E]
    [Algebra K E] (n : ℕ) (v : FinitePlace K) [Algebra (adicCompletionAt v) E]
    [IsScalarTower K (adicCompletionAt v) E] where

  localSymbol : HilbertSymbol (adicCompletionAt v) E n

  toFun : Kˣ → Kˣ → E

  toFun_eq : ∀ a b, toFun a b
    = localSymbol.toFun (adicCompletionAt.embeddedUnit v a)
        (adicCompletionAt.embeddedUnit v b)

namespace HilbertSymbolAtPrime

variable {K : Type u} [Field K] [NumberField K] {E : Type u} [Field E] [Algebra K E] {n : ℕ}
  {v : FinitePlace K} [Algebra (adicCompletionAt v) E]
  [IsScalarTower K (adicCompletionAt v) E]

structure Setup (K : Type u) [Field K] [NumberField K] (n : ℕ) where

  place : FinitePlace K

  primitiveRoot : ∃ ζ : K, IsPrimitiveRoot ζ n

def Setup.toFinitePlace (C : Setup K n) : FinitePlace K :=
  C.place

theorem Setup.spec (C : Setup K n) :
    (∃ ζ : K, IsPrimitiveRoot ζ n) ∧ (Setup.toFinitePlace C = C.place) :=
  ⟨C.primitiveRoot, rfl⟩

def Setup.ofPrimitiveRoot (v : FinitePlace K) {ζ : K} (hζ : IsPrimitiveRoot ζ n) : Setup K n where
  place := v
  primitiveRoot := ⟨ζ, hζ⟩

theorem Setup.ofPrimitiveRoot_place (v : FinitePlace K) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (Setup.ofPrimitiveRoot v hζ).place = v := rfl

theorem Setup.ofPrimitiveRoot_primitiveRoot (v : FinitePlace K) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) :
    ∃ h : IsPrimitiveRoot ζ n, (Setup.ofPrimitiveRoot v hζ).primitiveRoot = ⟨ζ, h⟩ :=
  ⟨hζ, rfl⟩

theorem toFun_apply (S : HilbertSymbolAtPrime K E n v) (a b : Kˣ) :
    S.toFun a b = S.localSymbol.toFun (adicCompletionAt.embeddedUnit v a)
      (adicCompletionAt.embeddedUnit v b) :=
  S.toFun_eq a b

noncomputable def restrict (v : FinitePlace K) [Algebra (adicCompletionAt v) E]
    [IsScalarTower K (adicCompletionAt v) E]
    (S : HilbertSymbol (adicCompletionAt v) E n) :
    HilbertSymbolAtPrime K E n v where
  localSymbol := S
  toFun := fun a b ↦ S.toFun (adicCompletionAt.embeddedUnit v a)
    (adicCompletionAt.embeddedUnit v b)
  toFun_eq := fun _ _ ↦ rfl

noncomputable def Setup.restrict (C : Setup K n) [Algebra (adicCompletionAt C.place) E]
    [IsScalarTower K (adicCompletionAt C.place) E]
    (S : HilbertSymbol (adicCompletionAt C.place) E n) :
    HilbertSymbolAtPrime K E n C.place :=
  HilbertSymbolAtPrime.restrict C.place S

def toLocal (S : HilbertSymbolAtPrime K E n v) : HilbertSymbol (adicCompletionAt v) E n :=
  S.localSymbol

end HilbertSymbolAtPrime

end NumberField
