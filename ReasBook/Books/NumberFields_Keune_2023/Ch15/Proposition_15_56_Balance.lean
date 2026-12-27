/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Index

@[expose] public noncomputable section
namespace NumberField.NFSplit
open Subgroup
variable {D G : Type*} [CommGroup D] [CommGroup G] [Finite G]

set_option maxHeartbeats 1000000 in
lemma square_bound {a b x y u v N : ℕ} (hN : 0 < N)
    (hu : x * a = N) (hv : y * b = N) (h : (a * u) * (b * v) = N * N)
    (hx : x ≤ v) (hy : y ≤ u) : v = x := by
  have hp : 0 < a := Nat.pos_of_mul_pos_left (hu.symm ▸ hN : 0 < x*a)
  have hq : 0 < b := Nat.pos_of_mul_pos_left (hv.symm ▸ hN : 0 < y*b)
  have he : y * v ≤ y * x := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
    calc
      _ ≤ u*v*(a*b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy)
      _ = a*u*(b*v) := by ac_rfl
      _ = N*N := h
      _ = y*b*(x*a) := congrArg₂ (· * ·) hv.symm hu.symm
      _ = _ := by ac_rfl
  exact le_antisymm (le_of_mul_le_mul_left he
    (Nat.pos_of_mul_pos_right (hv.symm ▸ hN : 0 < y*b))) hx

lemma product_index (A B : Subgroup D) (hh : A ⊔ B = ⊤) :
    A.index * B.index = (A ⊓ B).index := by
  have h := relIndex_mul_index (show A ≤ A ⊔ B from le_sup_left)
  rw [relIndex_sup_left,hh,index_top,mul_one] at h
  rw [← h,← inf_relIndex_right,relIndex_mul_index (show A ⊓ B ≤ B from inf_le_right)]

lemma mapped_index (A W : Subgroup D) (f : D →* G) (hf : Function.Surjective f)
    (hw : W ≤ f.ker) (ha : A.index ≠ 0) :
    (A.map f).index ≤ (A ⊔ W).index := by
  rw [index_map,MonoidHom.range_eq_top_of_surjective f hf,index_top,mul_one]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => ha (Nat.eq_zero_of_zero_dvd
    (h ▸ index_dvd_of_le (show A ≤ A ⊔ W from le_sup_left)))))
      (index_dvd_of_le (sup_le_sup_left hw _))

set_option maxHeartbeats 1000000 in
/-- Equality in the two complementary index bounds of the splitting argument. -/
lemma balance (A B W : Subgroup D) (f : D →* G) (hf : Function.Surjective f)
    (hw : W ≤ f.ker) (hh : A ⊔ B = ⊤)
    (hi : (A ⊓ B).index = (A ⊓ B).relIndex W * (A ⊓ B).relIndex W)
    (hp : 0 < (A ⊓ B).relIndex W)
    (hx : (A ⊓ B).relIndex (A ⊓ W) ≤ (B.map f).index)
    (hy : (A ⊓ B).relIndex (B ⊓ W) ≤ (A.map f).index) :
    (B.map f).index = (A ⊓ B).relIndex (A ⊓ W) := by
  have hprod := (product_index A B hh).trans hi
  have hpos : A.index * B.index ≠ 0 := hprod.trans_ne (Nat.mul_pos hp hp).ne'
  have h1 := mapped_index B W f hf hw (right_ne_zero_of_mul hpos)
  have h2 := mapped_index A W f hf hw (left_ne_zero_of_mul hpos)
  have hA := relIndex_mul_index (show A ≤ A ⊔ W from le_sup_left)
  have hB := relIndex_mul_index (show B ≤ B ⊔ W from le_sup_left)
  rw [relIndex_sup_left] at hA hB
  have ha : (A ⊓ B).relIndex (A ⊓ W) * A.relIndex W = (A ⊓ B).relIndex W := by
    rw [relIndex_inf_mul_relIndex,inf_eq_left.mpr (show A ⊓ B ≤ A from inf_le_left)]
  have hb : (A ⊓ B).relIndex (B ⊓ W) * B.relIndex W = (A ⊓ B).relIndex W := by
    rw [relIndex_inf_mul_relIndex,inf_eq_left.mpr (show A ⊓ B ≤ B from inf_le_right)]
  exact le_antisymm (h1.trans_eq (square_bound hp ha hb
    ((congrArg₂ (· * ·) hA hB).trans hprod) (hx.trans h1) (hy.trans h2))) hx

end NumberField.NFSplit
