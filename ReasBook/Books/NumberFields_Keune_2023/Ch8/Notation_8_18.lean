/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import NumberFields_Keune_2023.Ch8.Notation_8_12
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open Ideal Submodule

namespace NumberField.Ideal

noncomputable def countOfNormInClass (K : Type u) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n ∧ ClassGroup.mk0 I = C}

noncomputable def countOfNormLeInClass (K : Type u) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, countOfNormInClass K C n

theorem finite_setOf_absNorm_eq_and_mk0_eq
    (K : Type u) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) (n : ℕ) :
    {I : (Ideal (𝓞 K))⁰ | absNorm (I : Ideal (𝓞 K)) = n ∧
      ClassGroup.mk0 I = C}.Finite := by
  apply (Ideal.finite_setOf_absNorm_le₀ n).subset
  intro I hI
  exact hI.1.le

theorem countOfNormLeInClass_eq_card
    (K : Type u) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) (N : ℕ) :
    countOfNormLeInClass K C N =
      Nat.card {I : (Ideal (𝓞 K))⁰ //
        absNorm (I : Ideal (𝓞 K)) ≤ N ∧ ClassGroup.mk0 I = C} := by
  classical
  let s := Finset.Icc 1 N
  let F := fun m : ↥s =>
    {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) = m.val ∧ ClassGroup.mk0 I = C}
  let T := {I : (Ideal (𝓞 K))⁰ //
    absNorm (I : Ideal (𝓞 K)) ≤ N ∧ ClassGroup.mk0 I = C}
  letI : ∀ m : ↥s, Fintype (F m) := fun m =>
    (finite_setOf_absNorm_eq_and_mk0_eq K C m.val).fintype
  let e : (Σ m : ↥s, F m) ≃ T :=
    { toFun := fun x =>
        ⟨x.2.val, by
          refine ⟨?_, x.2.property.2⟩
          exact x.2.property.1.le.trans
            (Finset.mem_Icc.mp x.1.property).2⟩
      invFun := fun x =>
        ⟨⟨absNorm (x.val : Ideal (𝓞 K)), by
            apply Finset.mem_Icc.mpr
            refine ⟨Nat.one_le_iff_ne_zero.mpr ?_, x.property.1⟩
            intro h
            exact (mem_nonZeroDivisors_iff_ne_zero.mp x.val.property)
              (Ideal.absNorm_eq_zero_iff.mp h)⟩,
          ⟨x.val, rfl, x.property.2⟩⟩
      left_inv := by
        rintro ⟨⟨m, hm⟩, ⟨I, hI, hC⟩⟩
        change absNorm (I : Ideal (𝓞 K)) = m at hI
        subst m
        rfl
      right_inv := by
        rintro ⟨I, hI, hC⟩
        rfl }
  change (∑ n ∈ s, countOfNormInClass K C n) = Nat.card T
  calc
    (∑ n ∈ s, countOfNormInClass K C n) =
        ∑ m : ↥s, Nat.card (F m) := by
      exact (Finset.sum_attach s (countOfNormInClass K C)).symm
    _ = Nat.card (Σ m : ↥s, F m) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = Nat.card T := Nat.card_congr e

theorem countOfNorm_eq_sum_inClass (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    countOfNorm K n = ∑ C : ClassGroup (𝓞 K), countOfNormInClass K C n := by
  let F : ClassGroup (𝓞 K) → Type _ := fun C =>
    {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) = n ∧ ClassGroup.mk0 I = C}
  letI : ∀ C : ClassGroup (𝓞 K), Fintype (F C) :=
    fun C => (finite_setOf_absNorm_eq_and_mk0_eq K C n).fintype
  let e :
      {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} ≃
        (Σ C : ClassGroup (𝓞 K), F C) :=
    { toFun := fun I =>
        ⟨ClassGroup.mk0 I.val, ⟨I.val, I.property, rfl⟩⟩
      invFun := fun p =>
        ⟨p.2.val, p.2.property.1⟩
      left_inv := by
        intro I
        rfl
      right_inv := by
        rintro ⟨C, I, hI, hC⟩
        subst C
        rfl }
  change Nat.card
      {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} =
    ∑ C : ClassGroup (𝓞 K), Nat.card (F C)
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

theorem countOfNormLe_eq_sum_inClass (K : Type u) [Field K] [NumberField K] (N : ℕ) :
    countOfNormLe K N = ∑ C : ClassGroup (𝓞 K), countOfNormLeInClass K C N := by
  unfold countOfNormLe countOfNormLeInClass
  simp_rw [countOfNorm_eq_sum_inClass K]
  rw [Finset.sum_comm]

end NumberField.Ideal
