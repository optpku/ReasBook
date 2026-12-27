/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IsLocalRing
namespace LocalField.NFUnitNorm
set_option backward.isDefEq.respectTransparency false

open Polynomial
variable {B : Type*} [CommRing B] [IsLocalRing B] {I : Type*} [Fintype I] [Nonempty I]

open scoped Classical in
lemma slope (b t : I → B) (ht : ∀ i, t i * b i = 1) :
    (derivative (∏ i, (X + C (b i)))).eval 0 = (∑ i, t i) * (∏ i, b i) := by
  rw [derivative_prod_finset,eval_finsetSum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [derivative_add, derivative_X, derivative_C, add_zero,
    eval_one,mul_one,eval_prod,eval_add,eval_X,zero_add,eval_C]
  conv_rhs => rw [← Finset.mul_prod_erase _ b hi,← mul_assoc,ht,one_mul]

set_option maxHeartbeats 2000000 in
lemma simple_root [HenselianRing B (maximalIdeal B)] (p : B[X]) (hp : p.Monic)
    (h0 : residue B (p.eval 0) = 0) (hd : IsUnit (p.derivative.eval 0)) :
    ∃! a : B, residue B a = 0 ∧ p.eval a = 0 := by
  obtain ⟨a,ha,haz⟩ := HenselianRing.is_henselian (I := maximalIdeal B) p hp 0
    ((residue_eq_zero_iff _).mp h0) (hd.map (residue B))
  have hr : residue B a = 0 := by
    rw [residue_eq_zero_iff]; simpa using haz
  refine ⟨a,⟨hr,ha⟩,?_⟩
  rintro x ⟨hx,hx'⟩
  symm
  apply eq_of_eval_eq_zero_of_not_isUnit_sub ha hx'
  · rw [← residue_ne_zero_iff_isUnit,map_sub,hr,hx,sub_self]
    simp
  · rw [← residue_ne_zero_iff_isUnit,← eval_map_apply,hr,← map_zero (residue B),
      eval_map_apply,map_zero,residue_ne_zero_iff_isUnit]
    exact hd

set_option maxHeartbeats 2000000 in
/-- Hensel lifting for a product of linear factors with invertible
logarithmic derivative at zero. -/
lemma principal_lift [HenselianRing B (maximalIdeal B)] (b t : I → B)
    (ht : ∀ i, t i * b i = 1) (hs : IsUnit (∑ i, t i))
    (w : B) (hw : residue B w = 1) :
    ∃! a : B, residue B a = 0 ∧ (∏ i, (a + b i)) = w * ∏ i, b i := by
  let p := ∏ i, (X + C (b i))
  let f := p - C (w * ∏ i, b i)
  have hp : p.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have hd : 0 < p.degree := by
    let i := Classical.arbitrary I
    apply degree_pos_of_root hp.ne_zero (a := -(b i))
    unfold p
    rw [IsRoot,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hm : f.Monic := hp.sub_of_left (degree_C_le.trans_lt hd)
  have h0 : residue B (f.eval 0) = 0 := by simp [f,p,eval_prod,hw]
  have hu : IsUnit (f.derivative.eval 0) := by
    unfold f p
    rw [derivative_sub,derivative_C,sub_zero,slope b t ht]
    apply hs.mul
    exact IsUnit.prod_univ_iff.mpr fun i => isUnit_of_mul_isUnit_right (by rw [ht];exact isUnit_one)
  simpa only [f,p,eval_sub,eval_C,eval_prod,eval_add,eval_X,sub_eq_zero] using
    simple_root f hm h0 hu

end LocalField.NFUnitNorm
