/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Product
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public noncomputable section
namespace NFSign
open Polynomial Finset Complex
variable (p : ℕ) [hp : Fact p.Prime]
def zetaC (p : ℕ) := exp (2 * Real.pi * I / p)
def leg := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma G_eval : aeval (zetaC p) (G p) = gaussSum (leg p) ZMod.stdAddChar := by
  rw [G,map_sum,gaussSum]
  refine sum_congr rfl fun x _ => ?_
  have he := ZMod.stdAddChar_coe (N := p) (x.val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast] at he
  rw [map_mul,aeval_C,map_pow,aeval_X,he,zetaC,← Complex.exp_nat_mul]
  unfold leg
  rw [MulChar.ringHomComp_apply]
  congr 2
  try simp
  ring

set_option maxHeartbeats 1000000 in
lemma G_square (m : ℕ) (h : p = 2 * m + 1) :
    aeval (zetaC p) (G p)^2 = (-1:ℂ)^m * p := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  let f := Int.castRingHom ℂ
  have hne := (MulChar.ringHomComp_ne_one_iff (show Function.Injective f from Int.cast_injective)).mpr
    (quadraticChar_ne_one hc)
  rw [G_eval,leg,gaussSum_sq hne ((quadraticChar_isQuadratic (ZMod p)).comp f)
    (ZMod.isPrimitive_stdAddChar p),ZMod.card, MulChar.ringHomComp_apply,
    quadraticChar_neg_one hc,ZMod.card,ZMod.χ₄_eq_neg_one_pow (show p%2 = 1 by omega)]
  simp [f,show p/2 = m by omega,show (p-1)/2 = m by omega]

set_option maxHeartbeats 1000000 in
lemma G_eq_R (m : ℕ) (h : p = 2 * m + 1) :
    gaussSum (leg p) ZMod.stdAddChar = aeval (zetaC p) (R p m) := by
  have hz : IsPrimitiveRoot (zetaC p) p := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  rw [← G_eval]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((G_square p m h).trans (R_square hz m h).symm) with e|e
  · exact e
  have ep := hp.out.two_le
  have hw := mom_equal hz m (by omega) (G p) (-(R p m)) (by rw [map_neg];exact e)
  rw [G_moment p m h,Polynomial.map_neg,map_neg,R_moment p m h,neg_neg] at hw
  have ht : (2:ZMod p) = 0 := by linear_combination -hw
  have lt : 2 < p := by omega
  have : ((2:ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) lt
  exact (this (by simpa using ht)).elim
end NFSign
