/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Powers

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

local notation "S" => pairing.toFun
local notation "J" => uOf ι₄
local notation "L" => uOf ℓ
local notation "G" => uOf g₃
local notation "H" => uOf g₄

lemma g_h : S G H = 1 := by
  have h := (resolvent G).trans (orientation.2 G (at_unit_zero gen3_unit))
  rw [diagonal,← pow_mul,show (2*2:ℕ) = 4 by decide,order_four,one_mul] at h
  exact inv_eq_one.mp h

lemma i_h_eq : S J H = S J G ^ 2 := by
  have h := (resolvent J).trans (orientation.2 J (at_unit_zero i_unit))
  exact (eq_of_mul_inv_eq_one h).symm

lemma lambda_g_eq : S L G = S J G ^ 2 := by
  have h := stein_g
  rw [pairing.map_mul_left,pow_left,pow_left,cube] at h
  exact (eq_of_mul_inv_eq_one h).symm

lemma lambda_h : S L H = iota⁻¹ := by
  have h := (resolvent L).trans orientation.1
  rw [lambda_g_eq,← pow_mul,show (2*2:ℕ) = 4 by decide,order_four,one_mul] at h
  exact inv_eq_iff_eq_inv.mp h

lemma i_g : S J G = iota := by
  have h := stein_h
  rw [pairing.map_mul_left,pairing.map_mul_right,pairing.map_mul_right,
    pairing.map_mul_right,pairing.map_mul_right,pow_right,pow_right,
    pairing.swap_eq_inv L J,lambda_i,i_i,pairing.swap_eq_inv L H,lambda_h,
    pairing.swap_eq_inv J H,inv_pow,cube,inv_inv,pairing.swap_eq_inv G H,g_h] at h
  simp only [inv_one,one_pow,one_mul,mul_one,inv_inv,i_h_eq] at h
  have he : iota * S J G ^ 3 = 1 := by
    rw [pow_succ]
    convert h using 1
    ac_rfl
  rw [cube] at he
  exact (eq_of_mul_inv_eq_one he).symm

lemma i_h : S J H = -1 := by rw [i_h_eq,i_g,iota_sq]
lemma lambda_g : S L G = -1 := by rw [lambda_g_eq,i_g,iota_sq]
lemma g_g : S G G = -1 := by rw [diagonal,i_g,iota_sq]
lemma h_h : S H H = 1 := by rw [diagonal,i_h]; decide
lemma h_g : S H G = 1 := by rw [pairing.swap_eq_inv G,g_h,inv_one]

end GaussianInt.Quartic
