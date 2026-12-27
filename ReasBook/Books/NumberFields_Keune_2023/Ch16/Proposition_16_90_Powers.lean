/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Relations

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

lemma pow_left (a b : LambdaFieldˣ) (k : ℕ) : S (a^k) b = (S a b)^k := by
  change pairing.toMonoidHom (a^k) b = (pairing.toMonoidHom a b)^k
  rw [map_pow]
  rfl

lemma pow_right (a b : LambdaFieldˣ) (k : ℕ) : S a (b^k) = (S a b)^k :=
  map_pow (pairing.toMonoidHom a) b k

lemma cube (a b : LambdaFieldˣ) : S a b ^ 3 = (S a b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact order_four a b

lemma diagonal (a : LambdaFieldˣ) : S a a = S J a ^ 2 := by
  rw [pairing.self_eq_negOne,neg_one,pow_right,pairing.swap_eq_inv J,inv_pow]
  apply mul_eq_one_iff_inv_eq.mp
  rw [← pow_add]
  exact order_four J a

lemma i_i : S J J = 1 := by
  have h := diagonal J
  rw [pow_two] at h
  exact (mul_right_cancel ((one_mul (S J J)).trans h)).symm

lemma lambda_i : S L J = 1 := by
  have h := stein_i
  rw [pow_right,cube] at h
  exact inv_eq_one.mp h

lemma resolvent (a : LambdaFieldˣ) :
    S a G ^ 2 * (S a H)⁻¹ = S a (uOf rad) := by
  rw [← rad_congr,pairing.map_mul_right,pow_right,pow_right,cube]

end GaussianInt.Quartic
