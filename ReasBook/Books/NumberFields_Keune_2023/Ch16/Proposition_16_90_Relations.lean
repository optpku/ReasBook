/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Orientation
public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Congruence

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

lemma neg_one : SteinbergSymbol.negOne LambdaField = J^2 := by
  apply Units.ext
  rw [SteinbergSymbol.coe_negOne,Units.val_pow_eq_pow_val,coe_uOf sqrtd_ne,
    ← map_pow,show ι₄^2 = -1 by decide,map_neg,map_one]

lemma stein_i : S L (J^3) = 1 := by
  apply pairing.steinberg_add_eq_one
  rw [Units.val_pow_eq_pow_val,coe_uOf sqrtd_ne,coe_uOf lambda_ne_zero,
    ← map_pow,← map_add,show ι₄^3+ℓ = 1 by decide,map_one]

lemma stein_g : S (J^2*L^3) G = 1 := by
  apply pairing.steinberg_add_eq_one
  rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    coe_uOf sqrtd_ne,coe_uOf lambda_ne_zero,coe_uOf g₃_ne,← map_pow,← map_pow,
    ← map_mul,← map_add,show g₃ + ι₄^2*ℓ^3 = 1 by decide,map_one]

lemma stein_h : S (J*H) (L*J^3*G) = 1 := by
  apply pairing.steinberg_add_eq_one
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,coe_uOf sqrtd_ne,coe_uOf lambda_ne_zero,
    coe_uOf g₃_ne,coe_uOf g₄_ne,← map_pow,← map_mul,← map_add]
  rw [show ℓ*ι₄^3*g₃ + ι₄*g₄ = 1 by decide,map_one]

lemma rad_congr (a : LambdaFieldˣ) : S a (G^2*H^3) = S a (uOf rad) := by
  have hp : g₃^2*g₄^3 ∉ place.asIdeal := gen_unit _ (by decide)
  have hc : ℓ^7 ∣ rad - g₃^2*g₄^3 := ⟨(2+2*ι₄)*g₃^2,by decide⟩
  rw [congr_right rad_unit hp hc,uOf_mul (pow_ne_zero _ g₃_ne) (pow_ne_zero _ g₄_ne),
    uOf_pow g₃_ne,uOf_pow g₄_ne]

end GaussianInt.Quartic
