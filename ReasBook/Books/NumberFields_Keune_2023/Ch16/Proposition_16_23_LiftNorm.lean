/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_23_SimpleProduct
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IsLocalRing
namespace LocalField.NFUnitNorm
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [CommRing B] [IsLocalRing B]
    {G : Type*} [Group G] [Fintype G] (τ : G →* RingAut B)

lemma invariant_prod (g : G) (x : B) :
    τ g (∏ i, τ i x) = ∏ i, τ i x := by
  rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun i => by
    change τ g (τ i x) = τ (g * i) x
    rw [map_mul]
    rfl

variable [HenselianRing B (maximalIdeal B)]

set_option maxHeartbeats 2000000 in
/-- A trace-one direction makes every principal unit a norm.
Uniqueness in the zero residue class makes the lifted root invariant. -/
lemma principal_norm (t : B) (ht : IsUnit t) (hs : IsUnit (∑ i, τ i t))
    (w : B) (hw : residue B w = 1) (hw' : ∀ i, τ i w = w) :
    ∃ x : B, (∏ i, τ i x) = w := by
  let b : B := ↑ht.unit⁻¹
  have hb : t * b = 1 := ht.unit.val_inv
  have htb (i : G) : τ i t * τ i b = 1 := by rw [← map_mul,hb,map_one]
  obtain ⟨a,⟨ha,h⟩,hu⟩ := principal_lift (fun i => τ i b) (fun i => τ i t)
    htb hs w hw
  have fixed (g : G) : τ g a = a := by
    apply hu
    constructor
    · rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff] at ha
      exact fun he => ha (by simpa using he.map (τ g).symm)
    · calc
        _ = τ g (∏ i, (a + τ i b)) := by
          symm
          rw [map_prod]
          refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun i => ?_
          rw [map_add]
          change _ = τ g a + τ (g * i) b
          rw [map_mul]
          rfl
        _ = _ := by rw [h,map_mul,hw',invariant_prod]
  refine ⟨(a+b)*t,?_⟩
  simp only [map_mul,map_add,fixed,Finset.prod_mul_distrib,h]
  rw [mul_assoc,← Finset.prod_mul_distrib]
  simp only [show ∀ i, τ i b * τ i t = 1 from fun i => (mul_comm _ _).trans (htb i),
    Finset.prod_const_one,mul_one]

set_option maxHeartbeats 2000000 in
lemma lift_norm (t : B) (ht : IsUnit t) (hs : IsUnit (∑ i, τ i t))
    (w : B) (hw : IsUnit w) (hw' : ∀ i, τ i w = w)
    (y : B) (hy : residue B (∏ i, τ i y) = residue B w) :
    ∃ x : B, (∏ i, τ i x) = w := by
  let u := ∏ i, τ i y
  have hu : IsUnit u := (residue_ne_zero_iff_isUnit _).mp
    (hy.trans_ne ((residue_ne_zero_iff_isUnit _).mpr hw))
  let z : B := ↑hu.unit⁻¹
  have hz : u * z = 1 := hu.unit.val_inv
  have hwz : residue B (w*z) = 1 := by
    rw [map_mul,← hy,← map_mul,hz,map_one]
  have hf (g : G) : τ g (w*z) = w*z := by
    rw [map_mul,hw']
    congr 1
    apply hu.mul_left_cancel
    rw [hz,← show τ g u = u from invariant_prod τ g y,← map_mul,hz,map_one]
  obtain ⟨x,hx⟩ := principal_norm τ t ht hs _ hwz hf
  refine ⟨x*y,?_⟩
  simp only [map_mul,Finset.prod_mul_distrib,hx]
  change w*z*u = w
  rw [mul_assoc,mul_comm z,hz,mul_one]

end LocalField.NFUnitNorm
