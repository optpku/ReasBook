/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_165
public import NumberFields_Keune_2023.Ch9.Corollary_9_164
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Corollary 9.84 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField

universe u

open Finset

namespace NumberField

theorem legendreSym_quarterSum_eq_twice_classNumber {K : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {alpha : K}
    (h_alpha : alpha ^ 2 = (-(p : ℤ) : K)) :
    (classNumber K : ℤ) =
      2 * ∑ a ∈ Finset.Icc (1 : ℤ) (((p - 1) / 4 : ℕ) : ℤ), legendreSym p a := by
  have hp := (Fact.out : p.Prime)
  have h1 := hp.one_lt
  have hm : Squarefree (-(p:ℤ)) := (Nat.prime_iff_prime_int.mp hp).neg.squarefree
  have he : (quadraticDiscriminant (- -(p:ℤ))).natAbs = p := by
    rw [neg_neg,quadraticDiscriminant_of_mod_four_eq_one (by omega : (p:ℤ)%4 = 1)]
    simp
  have ho := Nat.odd_iff.mpr (show p%2 = 1 by omega)
  have hf := classNumber_imaginaryQuadratic_quarter_sum (-(p:ℤ)) hm (by omega)
    (by omega) (alpha := alpha) (by simpa using h_alpha)
  rw [he] at hf
  have hq : (NFSign.leg p).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hh := hf (NFSign.leg p) hq (nf_leg_primitive ho) (by rw [NFSign.leg_neg p ho,if_pos hp4])
  rw [show ((- -(p:ℤ)-1)/4).toNat = (p-1)/4 by omega] at hh
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,nf_leg_interval,hh]

end NumberField
