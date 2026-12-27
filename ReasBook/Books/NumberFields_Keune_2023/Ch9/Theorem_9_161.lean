/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_161_Double
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # Theorem 9.80 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

theorem classNumber_imaginaryQuadratic_eq_sum_chi_of_mod_four_eq_one (m : ℤ) (hm : Squarefree m)
    (hmod : m ≡ 1 [ZMOD 4]) (hmneg : m < -3) {K : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] {alpha : K} (h_alpha : alpha ^ 2 = (m : K))
    (χ : DirichletCharacter ℂ ((quadraticDiscriminant m).natAbs)) (hquad : χ.IsQuadratic)
    (hprim : χ.IsPrimitive) (hneg : χ (-1) = (Int.sign m : ℂ)) :
    (classNumber K : ℂ) = 1 / (2 - χ 2) * ∑ n ∈ Finset.Icc 1 ((-m - 1) / 2).toNat, χ n := by
  have h : m%4 = 1 := by simpa [Int.ModEq] using hmod
  have he := quadraticDiscriminant_of_mod_four_eq_one h
  let N := (quadraticDiscriminant m).natAbs
  have hn : N = m.natAbs := by simp [N,he]
  haveI : NeZero (quadraticDiscriminant m).natAbs := ⟨by change N ≠ 0;omega⟩
  haveI : Fact (Squarefree m) := ⟨hm⟩
  haveI : Fact (m ≠ 1) := ⟨by omega⟩
  have ho : χ (-1) = -1 := by rw [hneg,Int.sign_eq_neg_one_of_neg (by omega : m < 0)];simp
  have hne : χ ≠ 1 := by
    intro ht
    rw [ht,MulChar.one_apply (isUnit_one.neg)] at ho
    norm_num at ho
  have hg := NFSign.good_disc m hm _ rfl χ hquad hprim
  have ht := DirichletCharacter.gaussSum_quadratic_eq_discriminant_sqrt
    m hm (by omega) χ hquad hne hprim hneg
  have hd : quadraticDiscriminant m < 0 := by omega
  rw [if_neg hd.not_ge] at ht
  have ht' : gaussSum χ ZMod.stdAddChar = (Real.sqrt N:ℂ) * Complex.I := by
    rw [ht]
    unfold N
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast hd : (quadraticDiscriminant m:ℝ) < 0)]
  have h2 := NFHalf.two_val m hn (by omega) h χ hg
  have h2' : χ 2 ^ 2 = 1 := by rw [h2];split <;> norm_num
  have h2n : 2-χ 2 ≠ 0 := by rw [h2];split <;> norm_num
  have h0 : χ 0 = 0 := by
    have hc := map_mul χ (-1) 0
    rw [mul_zero,ho,neg_one_mul] at hc
    linear_combination hc/2
  have hN : N = 2*((-m-1)/2).toNat+1 := by omega
  have hw := NFHalf.half_weight χ hN h0 hne h2'
  have hl := NFQuarter.finite_L χ ho h0 hne hprim hquad
  rw [ht',← NFHalf.class_L m hn hmneg χ hg ho alpha h_alpha h] at hl
  have hnz : (N:ℂ) ≠ 0 := NeZero.ne _
  have hr : (Real.sqrt N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hp' : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hi := Complex.I_ne_zero
  change -(↑(Real.sqrt N) * Complex.I) * ((Real.pi:ℂ) * classNumber K / Real.sqrt N) =
    (↑Real.pi * Complex.I / N) * ∑ k ∈ Finset.range N, χ k * (k:ℂ) at hl
  field_simp at hl
  rw [one_div,← div_eq_inv_mul,eq_div_iff h2n]
  apply mul_left_cancel₀ hnz
  linear_combination -hw - (2-χ 2)*hl

end NumberField
