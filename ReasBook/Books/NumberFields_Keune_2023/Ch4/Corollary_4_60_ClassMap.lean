/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_58
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

universe u

namespace NumberField

namespace Quadratic

variable {K : Type u} [Field K] [NumberField K]

def sqrtD (D : ℤ) (ω : 𝓞 K) : 𝓞 K := 2 * ω - algebraMap ℤ (𝓞 K) D

def formGenerator (D : ℤ) (ω : 𝓞 K) (b : ℤ) : 𝓞 K :=
  ω - algebraMap ℤ (𝓞 K) ((D + b) / 2)

def formIdeal (D : ℤ) (ω : 𝓞 K) (a b : ℤ) : Ideal (𝓞 K) :=
  Ideal.span {algebraMap ℤ (𝓞 K) a, formGenerator D ω b}

theorem formIdeal_ne_bot (D : ℤ) (ω : 𝓞 K) (a b : ℤ) (ha : 0 < a) :
    formIdeal D ω a b ≠ ⊥ := by
  intro h
  have hm : algebraMap ℤ (𝓞 K) a ∈ formIdeal D ω a b := by
    unfold formIdeal
    apply Ideal.subset_span
    simp
  rw [h, Ideal.mem_bot] at hm
  have hne : (a : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  apply hne
  simpa using hm

theorem formIdeal_mem_nonZeroDivisors
    (D : ℤ) (ω : 𝓞 K) (a b : ℤ) (ha : 0 < a) :
    formIdeal D ω a b ∈ (Ideal (𝓞 K))⁰ := by
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact formIdeal_ne_bot D ω a b ha

def classOfVmTriple (D : ℤ) (ω : 𝓞 K) : ↥(RealQuadratic.Vm D) → ClassGroup (𝓞 K) :=
  fun p => ClassGroup.mk0 ⟨formIdeal D ω p.1.1 p.1.2.1,
    formIdeal_mem_nonZeroDivisors D ω p.1.1 p.1.2.1 p.2.1⟩

end Quadratic

end NumberField
