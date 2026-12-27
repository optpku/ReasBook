/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Identity
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import NumberFields_Keune_2023.Ch5.Proposition_5_67_FundamentalUnit
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic

/-! # Theorem 9.79 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

theorem classNumber_imaginaryQuadratic_eq_sum_chi_of_mod_four_eq_two_or_three (m : ℤ)
    (hm : Squarefree m) (hmod : m % 4 = 2 ∨ m % 4 = 3) (hmneg : m < 0) {K : Type u} [Field K]
    [NumberField K] [Algebra.IsQuadraticExtension ℚ K] {alpha : K} (h_alpha : alpha ^ 2 = (m : K))
    (χ : DirichletCharacter ℂ ((quadraticDiscriminant m).natAbs)) (hquad : χ.IsQuadratic)
    (hprim : χ.IsPrimitive) (hneg : χ (-1) = (Int.sign m : ℂ)) :
    (classNumber K : ℂ) = ∑ n ∈ Finset.Icc 1 (-m).toNat, χ n := by
  have h : m%4 ≠ 1 := by omega
  have he := quadraticDiscriminant_of_mod_four_ne_one h
  have hn : (quadraticDiscriminant m).natAbs = (4*m).natAbs := by rw [he]
  haveI : NeZero (quadraticDiscriminant m).natAbs := ⟨by omega⟩
  haveI : Fact (Squarefree m) := ⟨hm⟩
  haveI : Fact (m ≠ 1) := ⟨by omega⟩
  by_cases h1 : m = -1
  · subst m
    rw [NFQuarter.gaussian_class alpha (by simpa using h_alpha)]
    norm_num
  have ho : χ (-1) = -1 := by rw [hneg,Int.sign_eq_neg_one_of_neg hmneg];simp
  have hne : χ ≠ 1 := by
    intro ht
    rw [ht,MulChar.one_apply (isUnit_one.neg)] at ho
    norm_num at ho
  have hg := NFSign.good_disc m hm _ rfl χ hquad hprim
  have ht := DirichletCharacter.gaussSum_quadratic_eq_discriminant_sqrt
    m hm (by omega) χ hquad hne hprim hneg
  have hd : quadraticDiscriminant m < 0 := by omega
  rw [if_neg hd.not_ge] at ht
  apply NFQuarter.combine m alpha h_alpha h (by omega) hn χ ho hne hprim hquad hg
  rw [ht,Nat.cast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast hd : (quadraticDiscriminant m:ℝ) < 0)]

end NumberField
