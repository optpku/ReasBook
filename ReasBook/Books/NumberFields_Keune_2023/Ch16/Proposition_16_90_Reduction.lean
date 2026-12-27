/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Matrix
public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Exponents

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

lemma reduction {β : GaussianInt} (hp : IsPrimary β)
    {j k : Fin 4} (h : ℓ ^ 7 ∣ β - g₃ ^ j.val * g₄ ^ k.val)
    (a : LambdaFieldˣ) :
    S a (uOf β) = S a G ^ j.val * S a H ^ k.val := by
  have he : g₃^j.val*g₄^k.val ∉ place.asIdeal := by
    intro hm
    apply outside hp
    have hd : ℓ ∣ β - g₃^j.val*g₄^k.val := dvd_trans (dvd_pow_self _ (by decide : 7 ≠ 0)) h
    exact Ideal.mem_span_singleton.mpr (by
      simpa using dvd_add hd (Ideal.mem_span_singleton.mp hm))
  rw [congr_right (outside hp) he h,uOf_mul (pow_ne_zero _ g₃_ne) (pow_ne_zero _ g₄_ne),
    uOf_pow g₃_ne,uOf_pow g₄_ne,pairing.map_mul_right,pow_right,pow_right]

lemma prod_value {α β : GaussianInt} (hα : IsPrimary α) (hβ : IsPrimary β)
    {j k l n : Fin 4} (ha : ℓ ^ 7 ∣ α - g₃ ^ j.val * g₄ ^ k.val)
    (hb : ℓ ^ 7 ∣ β - g₃ ^ l.val * g₄ ^ n.val) :
    S (uOf α) (uOf β) = (-1 : GaussianIntˣ) ^ (j.val*l.val) := by
  rw [reduction hβ hb,pairing.swap_eq_inv G (uOf α),pairing.swap_eq_inv H (uOf α),
    reduction hα ha,reduction hα ha,g_g,g_h,h_g,h_h,one_pow,one_pow,mul_one,one_mul,
    inv_one,one_pow,mul_one,← inv_pow,show (-1 : GaussianIntˣ)⁻¹ = -1 by decide,← pow_mul]

lemma i_value {β : GaussianInt} (hβ : IsPrimary β)
    {j k : Fin 4} (h : ℓ ^ 7 ∣ β - g₃ ^ j.val * g₄ ^ k.val) :
    S J (uOf β) = iota ^ ((j.val:ℤ) + 2*k.val) := by
  rw [reduction hβ h,i_g,i_h,zpow_add,zpow_mul,zpow_natCast,zpow_natCast,
    show iota^(2:ℤ) = -1 from (zpow_natCast iota 2).trans iota_sq]

lemma lambda_value_on_primary {β : GaussianInt} (hβ : IsPrimary β)
    {j k : Fin 4} (h : ℓ ^ 7 ∣ β - g₃ ^ j.val * g₄ ^ k.val) :
    S L (uOf β) = iota ^ (2*(j.val:ℤ) - k.val) := by
  rw [reduction hβ h,lambda_g,lambda_h,zpow_sub,zpow_mul,zpow_natCast,zpow_natCast,
    show iota^(2:ℤ) = -1 from (zpow_natCast iota 2).trans iota_sq,inv_pow]

lemma mod_four {a b : ℤ} (h : a % 4 = b % 4) : iota ^ a = iota ^ b := by
  rw [zpow_eq_zpow_emod' a iota_four,zpow_eq_zpow_emod' b iota_four]
  exact congrArg (fun r : ℤ => iota ^ r) h

end GaussianInt.Quartic
