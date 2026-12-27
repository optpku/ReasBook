/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Definition_16_34_HilbertSymbolAtPrime
public import NumberFields_Keune_2023.Ch16.Proposition_16_35
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ULift
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public section

noncomputable section

universe u

open scoped BigOperators

namespace NumberField

namespace HilbertSymbolProduct

variable (K : Type u) [Field K] [NumberField K] [Algebra K ℂ]

noncomputable def atPlace {n : ℕ} [∀ v : FinitePlace K, Algebra (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    [∀ v : FinitePlace K, IsScalarTower K (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    (S : ∀ v : FinitePlace K, HilbertSymbolAtPrime K (ULift.{u, 0} ℂ) n v) (a b : Kˣ) :
    FinitePlace K ⊕ InfinitePlace K → ULift.{u, 0} ℂ :=
  letI := Classical.decPred (fun w : InfinitePlace K ↦ w.IsReal)
  Sum.elim (fun v => (S v).toFun a b) fun w =>
    if hw : w.IsReal then
      if n = 2 then
        ULift.up ((HilbertSymbol.realQuadratic).toFun
        (Units.map (InfinitePlace.embedding_of_isReal hw).toMonoidHom a)
        (Units.map (InfinitePlace.embedding_of_isReal hw).toMonoidHom b))
      else 1
    else 1

theorem atPlace_inl {n : ℕ} [∀ v : FinitePlace K, Algebra (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    [∀ v : FinitePlace K, IsScalarTower K (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    (S : ∀ v : FinitePlace K, HilbertSymbolAtPrime K (ULift.{u, 0} ℂ) n v) (a b : Kˣ)
    (v : FinitePlace K) : atPlace K S a b (Sum.inl v) = (S v).toFun a b := rfl

/-- The value of `atPlace` at a real place `w` is the quadratic Hilbert symbol `(a, b)_2` of the
images of `a`, `b` under the chosen real embedding of `K` at `w`. -/
theorem atPlace_inr_isReal {n : ℕ}
    [∀ v : FinitePlace K, Algebra (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    [∀ v : FinitePlace K, IsScalarTower K (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    (S : ∀ v : FinitePlace K, HilbertSymbolAtPrime K (ULift.{u, 0} ℂ) n v) (a b : Kˣ)
    (w : InfinitePlace K) (hw : w.IsReal) (hn : n = 2) :
    atPlace K S a b (Sum.inr w) = ULift.up ((HilbertSymbol.realQuadratic).toFun
      (Units.map (InfinitePlace.embedding_of_isReal hw).toMonoidHom a)
      (Units.map (InfinitePlace.embedding_of_isReal hw).toMonoidHom b)) := by
  classical
  simp [atPlace, hw, hn]

/-- The value of `atPlace` at a complex place `w` is `1`. -/
theorem atPlace_inr_isComplex {n : ℕ}
    [∀ v : FinitePlace K, Algebra (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    [∀ v : FinitePlace K, IsScalarTower K (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    (S : ∀ v : FinitePlace K, HilbertSymbolAtPrime K (ULift.{u, 0} ℂ) n v) (a b : Kˣ)
    (w : InfinitePlace K) (hw : w.IsComplex) : atPlace K S a b (Sum.inr w) = 1 := by
  classical
  simp [atPlace, hw]

/-- The product of the all-place factors. Use this with finite multiplicative support;
the index type of finite places is infinite. -/
noncomputable def prod {n : ℕ}
    [∀ v : FinitePlace K, Algebra (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    [∀ v : FinitePlace K, IsScalarTower K (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    (S : ∀ v : FinitePlace K, HilbertSymbolAtPrime K (ULift.{u, 0} ℂ) n v) (a b : Kˣ) :
    ULift.{u, 0} ℂ :=
  ∏ᶠ p : FinitePlace K ⊕ InfinitePlace K, atPlace K S a b p

/-- When the factors are `n`-th roots of unity, so is their product. -/
theorem prod_pow_eq_one {n : ℕ}
    [∀ v : FinitePlace K, Algebra (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    [∀ v : FinitePlace K, IsScalarTower K (adicCompletionAt v) (ULift.{u, 0} ℂ)]
    (S : ∀ v : FinitePlace K, HilbertSymbolAtPrime K (ULift.{u, 0} ℂ) n v) (a b : Kˣ)
    (hpow : ∀ p, atPlace K S a b p ^ n = 1) :
    prod K S a b ^ n = 1 :=
  finprod_induction (fun x : ULift.{u, 0} ℂ ↦ x ^ n = 1) (one_pow n)
    (fun x y hx hy ↦ by rw [mul_pow, hx, hy, mul_one]) hpow

end HilbertSymbolProduct

end NumberField

end
