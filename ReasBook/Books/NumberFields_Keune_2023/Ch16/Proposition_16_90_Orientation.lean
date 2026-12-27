/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Generators
public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Cyclotomic
public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Gauss

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

open LocalField
attribute [local instance] char_zero

set_option maxHeartbeats 2500000 in
/-- On the Gauss resolvent all units act trivially, whereas λ acts by i.
This determines which of the two reciprocal conventions is being used. -/
lemma orientation :
    pairing.toFun (uOf ℓ) (uOf rad) = iota ∧
      ∀ a : LambdaFieldˣ, LocalField.valuation LambdaField a = 0 →
        pairing.toFun a (uOf rad) = 1 := by
  obtain ⟨U,d,g,z,hz,hφ⟩ := cyclotomic_layer
  letI := d
  letI := g
  let f := algebraMap LambdaField U
  let i := f (emb ι₄)
  let r := gauss i z
  have hi : i^2 = -1 := by
    unfold i
    rw [← map_pow,← map_pow,show ι₄ ^ 2 = -1 by decide,map_neg,map_one,map_neg,map_one]
  have hr : r^4 = f (uOf rad : LambdaField) := by
    unfold r
    rw [gauss_fourth hi hz,coe_uOf rad_ne,rad,show g₃ = -1+2*ι₄ by decide]
    simp only [map_mul,map_ofNat,map_pow,map_add,map_neg,map_one,i]
  have hn : r ≠ 0 := by
    intro h
    have hu : f (uOf rad : LambdaField) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero _)
    exact hu (by rw [← hr,h,zero_pow (by decide : 4 ≠ 0)])
  constructor
  · have ha : action U (uOf ℓ) r = i * r := by
      have h := (hφ (uOf ℓ)).2 at_lambda
      have he : action U (uOf ℓ) i = i := AlgEquiv.commutes _ _
      simpa only [r,gauss,map_sub,map_mul,map_pow,h,he] using
        (show gauss i (z^2) = i * r from gauss_square_action hi hz.pow_eq_one)
    apply Units.ext
    apply emb_injective
    apply f.injective
    rw [value_eq _ _ r hr,ha,mul_div_cancel_right₀ _ hn,coe_iota]
  · intro a ha
    apply Units.ext
    apply emb_injective
    apply f.injective
    rw [value_eq _ _ r hr,(hφ a).1 ha,AlgEquiv.one_apply,div_self hn,Units.val_one,
      map_one,map_one]

end GaussianInt.Quartic
