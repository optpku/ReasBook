/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_165_Sum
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

/-! # Theorem 9.83 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open Finset

namespace NumberField

open DirichletCharacter

set_option maxHeartbeats 1100000 in
lemma nf_twist_sum (m : ℤ) (hm : Squarefree m) (hmod : m % 4 = 3) (hmneg : m < -1)
    {K : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] {alpha : K}
    (h_alpha : alpha ^ 2 = (m : K)) {N : ℕ} [NeZero N] (hn : N = (-m).toNat)
    (χ : DirichletCharacter ℂ N) (hq : χ.IsQuadratic) (hp : χ.IsPrimitive) (ho : χ (-1) = 1) :
    (classNumber K : ℂ) = 2 * ∑ k ∈ Finset.Icc 1 (((-m - 1) / 4).toNat), χ k := by
  have h4 : N%4 = 1 := by omega
  have hc : Nat.Coprime 4 N := by
    have h : Nat.Coprime 2 N := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact h.mul_left h
  haveI : NeZero (Nat.lcm 4 N) := ⟨by rw [hc.lcm_eq_mul];exact mul_ne_zero (by decide) (NeZero.ne N)⟩
  have hD : (quadraticDiscriminant m).natAbs = Nat.lcm 4 N := by
    rw [quadraticDiscriminant_of_mod_four_ne_one (by omega : m%4 ≠ 1),hc.lcm_eq_mul];omega
  have hf := classNumber_imaginaryQuadratic_eq_sum_chi_of_mod_four_eq_two_or_three
    m hm (Or.inr hmod) (by omega) h_alpha
  rw [hD] at hf
  have hneg : chiNegOne (-1) = -1 := by
    change ((ZMod.χ₄ (-1) : ℤ):ℂ) = -1
    rw [show ZMod.χ₄ (-1) = (-1:ℤ) by decide];norm_num
  have he := hf (chiNegOne.mul χ) (NFTwist.quad_mul χ hq)
    (NFTwist.prim_mul _ _ NFTwist.prim_four hp hc)
    (by rw [NFSign.mul_neg_one,ho,hneg,Int.sign_eq_neg_one_of_neg (by omega : m < 0)];simp)
  rw [he,← hn,show ((-m-1)/4).toNat = (N-1)/4 by omega,← NFTwist.reduce χ h4 hp hq ho (by omega)]
  exact Finset.sum_congr rfl (fun k _ => NFCRT.prod_eval _ _ hc k)

set_option maxHeartbeats 1100000 in
/-- The class number of `ℚ(√m)` for `m < -1` and `m ≡ 3 mod 4` is twice the sum of the
character of `ℚ(√(-m))` over `1 ≤ k ≤ (-m - 1)/4`. -/
theorem classNumber_imaginaryQuadratic_quarter_sum (m : ℤ)
    (hm : Squarefree m) (hmod : m % 4 = 3) (hmneg : m < -1) {K : Type u}
    [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] {alpha : K}
    (h_alpha : alpha ^ 2 = (m : K))
    (χ : DirichletCharacter ℂ (quadraticDiscriminant (-m)).natAbs) (hquad : χ.IsQuadratic)
    (hprim : χ.IsPrimitive) (heven : χ (-1) = 1) :
    (classNumber K : ℂ) = 2 * ∑ k ∈ Finset.Icc 1 (((-m - 1) / 4).toNat), χ k := by
  have he : (quadraticDiscriminant (-m)).natAbs = (-m).toNat := by
    rw [quadraticDiscriminant_of_mod_four_eq_one (by omega : (-m)%4 = 1)]
    omega
  haveI : NeZero (quadraticDiscriminant (-m)).natAbs := ⟨by omega⟩
  exact nf_twist_sum m hm hmod hmneg h_alpha he χ hquad hprim heven

/-- The real quadratic character has conductor `-m`. The imaginary field has discriminant `4m`. -/
theorem classNumber_imaginaryQuadratic_quarter_sum_level
    (m : ℤ) (hm : Squarefree m) (hmod : m % 4 = 3) (hmneg : m < -1) :
    quadraticDiscriminant m = 4 * m ∧ quadraticDiscriminant (-m) = -m := by
  exact ⟨quadraticDiscriminant_of_mod_four_ne_one (by omega),
    quadraticDiscriminant_of_mod_four_eq_one (by omega)⟩

end NumberField
