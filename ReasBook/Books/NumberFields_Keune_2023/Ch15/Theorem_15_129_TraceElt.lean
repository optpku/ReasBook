/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import NumberFields_Keune_2023.Ch15.Theorem_15_129_Annihilator

@[expose] public noncomputable section
universe u v w
open scoped Pointwise
open Module Finset
namespace Subgroup.NFTransfer
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [CommGroup A] [Fintype A]

def aug (A : Type u) [CommGroup A] : MonoidAlgebra ℤ A →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ A (1 : A →* ℤ)).toRingHom

lemma aug_of (a : A) : aug A (MonoidAlgebra.of ℤ A a) = 1 :=
  MonoidAlgebra.lift_of (1 : A →* ℤ) a

def traceElt (A : Type u) [CommGroup A] [Fintype A] : MonoidAlgebra ℤ A :=
  ∑ a : A, MonoidAlgebra.of ℤ A a

lemma trace_coeff (a : A) : (traceElt A).coeff a = 1 := by
  change (∑ b : A, MonoidAlgebra.single b (1 : ℤ)).coeff a = 1
  rw [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  simp

lemma trace_aug : aug A (traceElt A) = Nat.card A := by
  simp only [traceElt,map_sum,aug_of,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]

set_option maxHeartbeats 2000000 in
/-- An invariant element with small nonzero augmentation is the norm, up to sign. -/
lemma invariant (r : MonoidAlgebra ℤ A)
    (hi : ∀ a : A, r * (MonoidAlgebra.of ℤ A a - 1) = 0)
    (hp : 0 < (aug A r).natAbs) (hle : (aug A r).natAbs ≤ Nat.card A) :
    r = traceElt A ∨ r = -traceElt A := by
  let c := r.coeff 1
  have he : r = c • traceElt A := by
    ext a
    have ha := hi a
    rw [mul_sub,mul_one,sub_eq_zero] at ha
    have hh := congrArg (fun z : MonoidAlgebra ℤ A => z.coeff a) ha
    change (r * MonoidAlgebra.single a 1).coeff a = r.coeff a at hh
    rw [MonoidAlgebra.coeff_mul_single_apply,mul_inv_cancel,mul_one] at hh
    rw [MonoidAlgebra.coeff_smul_apply,trace_coeff,smul_eq_mul,mul_one]
    exact hh.symm
  have hh : (aug A r).natAbs = c.natAbs * Nat.card A := by
    rw [he,map_zsmul,trace_aug,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul,Int.natAbs_natCast]
  rw [hh] at hp hle
  have hc : c.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa only [one_mul] using hle) (show 0 < Nat.card A from Nat.card_pos)
  have hc' : c.natAbs ≠ 0 := fun h => by rw [h,zero_mul] at hp;exact (lt_irrefl _ hp)
  have hu : c = 1 ∨ c = -1 := by omega
  rcases hu with h|h
  · left;simpa [h] using he
  · right;simpa [h] using he

end Subgroup.NFTransfer
