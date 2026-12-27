/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_161
public import NumberFields_Keune_2023.Ch3.Remark_3_21_ResidueExcess
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Corollary 9.82 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField

universe u

open Finset

namespace NumberField

open NFSign Finset DirichletCharacter

set_option maxHeartbeats 1200000 in
lemma nf_leg_primitive {p : ℕ} [hp : Fact p.Prime] (ho : Odd p) :
    DirichletCharacter.IsPrimitive (leg p) := by
  have he : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n];obtain ⟨k,hk⟩ := ho;omega
  have hl : leg p ≠ 1 := (MulChar.ringHomComp_ne_one_iff
    (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr (quadraticChar_ne_one he)
  rw [isPrimitive_def]
  exact ((Nat.dvd_prime hp.out).mp (conductor_dvd_level _)).resolve_left
    (fun h => hl (eq_one_iff_conductor_eq_one.mpr h))

lemma nf_leg_interval {p : ℕ} [Fact p.Prime] (a : ℕ) :
    ((∑ k ∈ Icc (1:ℤ) (a:ℤ), legendreSym p k : ℤ):ℂ) =
      ∑ k ∈ Icc (1:ℕ) a, leg p k := by
  rw [Int.cast_sum]
  symm
  refine sum_bij' (fun k _ => (k:ℤ)) (fun k _ => k.toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk;rw [mem_Icc] at hk ⊢;omega
  · intro k hk;rw [mem_Icc] at hk ⊢;omega
  · intro k _;simp
  · intro k hk;rw [mem_Icc] at hk;omega
  · intro k _;rw [leg_nat,← jacobiSym.legendreSym.to_jacobiSym]

set_option maxHeartbeats 1200000 in
lemma nf_half_prime {K : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : p ≠ 3)
    {alpha : K} (hx : alpha ^ 2 = -((p : ℚ) : K)) :
    (∑ a ∈ Icc (1:ℤ) (((p-1)/2:ℕ):ℤ), legendreSym p a) =
      (2 - ZMod.χ₈ p) * (classNumber K:ℤ) := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hm : Squarefree (-(p:ℤ)) := by
    exact (Nat.prime_iff_prime_int.mp hp.out).neg.squarefree
  have hd : (-(p:ℤ))%4 = 1 := by omega
  have he : (quadraticDiscriminant (-(p:ℤ))).natAbs = p := by
    rw [quadraticDiscriminant_of_mod_four_eq_one hd];simp
  have hf := classNumber_imaginaryQuadratic_eq_sum_chi_of_mod_four_eq_one
    (-(p:ℤ)) hm (show _ ≡ _ [ZMOD 4] from hd) (by omega) (alpha := alpha) (by simpa using hx)
  rw [he] at hf
  have hq : (leg p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hh := hf (leg p) hq (nf_leg_primitive ho) (by
    rw [leg_neg p ho,if_neg (by omega : p%4 ≠ 1),Int.sign_eq_neg_one_of_neg (by omega : -(p:ℤ)<0)]
    simp)
  have ht : leg p 2 = (ZMod.χ₈ p:ℂ) := by
    have h := leg_nat p 2
    rw [← jacobiSym.legendreSym.to_jacobiSym] at h
    norm_num only [Nat.cast_ofNat,legendreSym.at_two (p := p) (by omega : p ≠ 2)] at h
    exact h
  have hn : 2-leg p 2 ≠ 0 := by
    rw [ht,ZMod.χ₈_nat_eq_if_mod_eight];split_ifs <;> norm_num
  rw [show ((- -(p:ℤ)-1)/2).toNat = (p-1)/2 by omega,one_div,← div_eq_inv_mul,
    eq_div_iff hn,ht] at hh
  apply Int.cast_injective (α := ℂ)
  rw [nf_leg_interval,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,← hh,mul_comm]

set_option maxHeartbeats 1200000 in
theorem legendreSym_firstHalf_eq_classNumber_of_mod_eight_eq_seven {K : Type u} [Field K]
    [NumberField K] [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hp8 : p % 8 = 7) {alpha : K}
    (h_alpha : alpha ^ 2 = -((p : ℚ) : K)) :
    ∑ a ∈ Finset.Icc (1 : ℤ) (((p - 1) / 2 : ℕ) : ℤ), legendreSym p a =
      (classNumber K : ℤ) := by
  rw [nf_half_prime hp4 (by omega) h_alpha,ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num [hp8,show p%2 = 1 by omega]

set_option maxHeartbeats 1200000 in
theorem legendreSym_firstHalf_eq_three_mul_classNumber_of_mod_eight_eq_three {K : Type u}
    [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] {p : ℕ}
    [Fact p.Prime] (hp3 : p ≠ 3) (hp4 : p % 4 = 3) (hp8 : p % 8 = 3) {alpha : K}
    (h_alpha : alpha ^ 2 = -((p : ℚ) : K)) :
    ∑ a ∈ Finset.Icc (1 : ℤ) (((p - 1) / 2 : ℕ) : ℤ), legendreSym p a =
      3 * (classNumber K : ℤ) := by
  rw [nf_half_prime hp4 hp3 h_alpha,ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num [hp8,show p%2 = 1 by omega]

theorem quadraticDiscriminant_neg_of_mod_four_eq_three (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    quadraticDiscriminant (-(p : ℤ)) = -(p : ℤ) := quadraticDiscriminant_of_mod_four_eq_one (by omega)

set_option maxHeartbeats 1200000 in
theorem legendreSum_eq_excess {p : ℕ} [Fact p.Prime] [NeZero p] :
    ∑ a ∈ Finset.Icc (1 : ℤ) (((p - 1) / 2 : ℕ) : ℤ), legendreSym p a =
      ZMod.residueExcess_firstHalf p := by
  classical
  unfold ZMod.residueExcess_firstHalf ZMod.residueExcess
  rw [← sum_boole,← sum_boole,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hn : (k:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [mem_Icc] at hk
    exact fun h => (Int.le_of_dvd (by omega) h).not_gt (by omega)
  by_cases hs : IsSquare (k:ZMod p)
  · simp [IsQuadraticResidue,IsQuadraticNonresidue,hn,hs,(legendreSym.eq_one_iff p hn).mpr hs]
  · have e : legendreSym p k = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hs
    simp [IsQuadraticResidue,IsQuadraticNonresidue,hn,hs,e]

end NumberField
