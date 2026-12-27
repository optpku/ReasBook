/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Local

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

lemma emb_ne {x : GaussianInt} (h : x ≠ 0) : emb x ≠ 0 :=
  fun e => h (emb_injective (e.trans (map_zero _).symm))

/-- Interpret a nonzero Gaussian integer as a unit of the completed field.
The value at zero only totalizes the notation and is never used in the formulas. -/
def uOf (x : GaussianInt) : LambdaFieldˣ :=
  if h : x = 0 then 1 else Units.mk0 (emb x) (emb_ne h)

lemma coe_uOf {x : GaussianInt} (hx : x ≠ 0) : (uOf x : LambdaField) = emb x := by
  simp [uOf,hx]

lemma uOf_mul {x y : GaussianInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    uOf (x*y) = uOf x * uOf y := by
  apply Units.ext
  rw [coe_uOf (mul_ne_zero hx hy),Units.val_mul,coe_uOf hx,coe_uOf hy,map_mul]

lemma uOf_pow {x : GaussianInt} (hx : x ≠ 0) (a : ℕ) :
    uOf (x^a) = uOf x ^ a := by
  apply Units.ext
  rw [coe_uOf (pow_ne_zero _ hx),Units.val_pow_eq_pow_val,coe_uOf hx,map_pow]

lemma lift_root (x : rootsOfUnity 4 LambdaField) :
    ∃ u : GaussianIntˣ, emb (u:GaussianInt) = ((x : LambdaFieldˣ):LambdaField) := by
  obtain ⟨k,_,hk⟩ := primitive_emb.eq_pow_of_pow_eq_one
    (congrArg (fun y : LambdaFieldˣ => (y:LambdaField)) x.property)
  refine ⟨iota^k,?_⟩
  rw [Units.val_pow_eq_pow_val,coe_iota,map_pow]
  exact hk

/-- Identification of fourth roots in the completed field with the
embedded Gaussian units, retaining the chosen image of i. -/
def back : rootsOfUnity 4 LambdaField →* GaussianIntˣ where
  toFun x := Classical.choose (lift_root x)
  map_one' := by
    apply Units.ext
    apply emb_injective
    rw [Classical.choose_spec (lift_root 1),Units.val_one,map_one]
    rfl
  map_mul' x y := by
    apply Units.ext
    apply emb_injective
    rw [Classical.choose_spec (lift_root (x*y)),Units.val_mul,map_mul,
      Classical.choose_spec (lift_root x),Classical.choose_spec (lift_root y)]
    rfl

lemma emb_back (x : rootsOfUnity 4 LambdaField) :
    emb (back x : GaussianInt) = ((x:LambdaFieldˣ):LambdaField) :=
  Classical.choose_spec (lift_root x)

lemma back_four (x : rootsOfUnity 4 LambdaField) : back x ^ 4 = 1 := by
  have hx : x^4 = 1 := Subtype.ext x.property
  rw [← map_pow,hx,map_one]

lemma char_zero : CharZero LambdaField := by
  refine ⟨fun a b h => ?_⟩
  apply Nat.cast_injective (R := GaussianInt)
  apply emb_injective
  rw [map_natCast,map_natCast]
  exact h

end GaussianInt.Quartic
