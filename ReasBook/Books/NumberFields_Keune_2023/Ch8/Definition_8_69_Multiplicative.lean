/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

namespace NumberField.Ideal

variable {K : Type u} [Field K] [NumberField K]

def IsMultiplicativeOfComaximal (b : (Ideal (𝓞 K))⁰ → ℂ) : Prop :=
  ∀ ⦃𝔞 𝔟 : (Ideal (𝓞 K))⁰⦄,
    IsCoprime (𝔞 : Ideal (𝓞 K)) (𝔟 : Ideal (𝓞 K)) → b (𝔞 * 𝔟) = b 𝔞 * b 𝔟

def IsCompletelyMultiplicativeOnNonzeroIdeals (b : (Ideal (𝓞 K))⁰ → ℂ) : Prop :=
  ∀ 𝔞 𝔟 : (Ideal (𝓞 K))⁰, b (𝔞 * 𝔟) = b 𝔞 * b 𝔟

def mulMonoidHom (f : (Ideal (𝓞 K))⁰ → ℂ) (h1 : f 1 = 1)
    (hmul : ∀ 𝔞 𝔟 : (Ideal (𝓞 K))⁰, f (𝔞 * 𝔟) = f 𝔞 * f 𝔟) :
    (Ideal (𝓞 K))⁰ →* ℂ :=
  { toFun := f
    map_one' := h1
    map_mul' := hmul }

end NumberField.Ideal
