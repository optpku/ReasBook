/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Generators
public import NumberFields_Keune_2023.Ch11.Theorem_11_38

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

open IsLocalRing
attribute [local instance] char_zero

set_option maxHeartbeats 1700000 in

lemma fourth_of_congr {x y : GaussianInt} (hx : x ∉ place.asIdeal)
    (hy : y ∉ place.asIdeal) (h : ℓ ^ 7 ∣ x - y) :
    ∃ c : LambdaFieldˣ, c^4 = uOf x / uOf y := by
  have hu {z : GaussianInt} (hz : z ∉ place.asIdeal) : uOf z ∈ ΛO.unitGroup :=
    by
      change uOf z ∈ Λv.valuationSubring.unitGroup
      rw [Valuation.mem_unitGroup_iff]
      exact at_unit hz
  letI : CharP (ResidueField Λv.valuationSubring) 2 := residue_char
  have ht : 2 * (padicValNat 2 4 * (2 - 1) + 1) < 7 * (2 - 1) := by
    rw [show padicValNat 2 4 = 2 from padicValNat.prime_pow (p:=2) 2]
    decide
  apply ValuationSubring.exists_pow_eq_of_mem_higherPrincipalUnitGroup (p:=2)
    Λv value_surjective 2 (by simpa using two_value) (by decide) ht
  obtain ⟨d,hd⟩ := h
  let f := algebraMap GaussianInt ΛO
  let y' : ΛO := ⟨(uOf y : LambdaField)⁻¹,by
    change Λv (uOf y : LambdaField)⁻¹ ≤ 1
    rw [map_inv₀,at_unit hy,inv_one]⟩
  have hl : f ℓ ∈ maximalIdeal ΛO := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (integer_zero ℓ).mpr (dvd_refl _)
  refine ⟨ΛO.unitGroup.div_mem (hu hx) (hu hy), f ℓ ^ 7 * f d * y',?_,?_⟩
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hl _))
  · rw [Units.val_div_eq_div_val]
    change (uOf x : LambdaField) / (uOf y : LambdaField) =
      1 + emb ℓ ^ 7 * emb d * (uOf y : LambdaField)⁻¹
    have he := congrArg emb hd
    rw [map_sub,map_mul,map_pow] at he
    rw [coe_uOf (outside_ne hx),coe_uOf (outside_ne hy),← he,sub_mul,
      mul_inv_cancel₀ (emb_ne (outside_ne hy)),div_eq_mul_inv]
    ring

lemma congr_right {x y : GaussianInt} (hx : x ∉ place.asIdeal)
    (hy : y ∉ place.asIdeal) (h : ℓ ^ 7 ∣ x - y) (a : LambdaFieldˣ) :
    pairing.toFun a (uOf x) = pairing.toFun a (uOf y) := by
  obtain ⟨c,hc⟩ := fourth_of_congr hx hy h
  change pairing.toMonoidHom a (uOf x) = pairing.toMonoidHom a (uOf y)
  apply div_eq_one.mp
  rw [← map_div,← hc,map_pow]
  exact order_four a c

lemma congr_left {x y : GaussianInt} (hx : x ∉ place.asIdeal)
    (hy : y ∉ place.asIdeal) (h : ℓ ^ 7 ∣ x - y) (a : LambdaFieldˣ) :
    pairing.toFun (uOf x) a = pairing.toFun (uOf y) a := by
  rw [pairing.swap_eq_inv a,pairing.swap_eq_inv a,congr_right hx hy h]

end GaussianInt.Quartic
