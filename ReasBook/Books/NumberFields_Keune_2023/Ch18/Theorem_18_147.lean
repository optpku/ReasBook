/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Theorem_18_147_OddSylow

/-! # Theorem 18.77 · Keune, *Number Fields* -/

@[expose] public noncomputable section
open scoped Pointwise ArithmeticFunction.Moebius commutatorElement
open Subgroup
namespace NumberField.PrimePairs
universe u
set_option backward.isDefEq.respectTransparency false
variable {G : Type u} [Group G] [Fintype G] {p q : ℕ}

lemma conj_decomp (x y : G) : MulAut.conj x y = ⁅x,y⁆ * y := by
  rw [MulAut.conj_apply,commutatorElement_def,inv_mul_cancel_right]

lemma iter_conj {x y b : G} (hb : Commute x b) (he : MulAut.conj x y = b * y)
    (n : ℕ) : MulAut.conj (x^n) y = (b^n)*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',map_mul,MulAut.mul_apply,ih,map_mul,map_pow,he,
      show MulAut.conj x b = b by rw [MulAut.conj_apply,hb.eq,mul_inv_cancel_right],
      pow_succ, mul_assoc]

lemma norm_elem_of_cyclic (C : Subgroup G) [IsCyclic C] [C.Normal] {b : G}
    (hb : b ∈ C) (x : G) : x ∈ normalizer (zpowers b) := by
  rw [mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
  change zpowers (MulAut.conj x b) = zpowers b
  apply common_unique (H:=C) _ (zpowers_le.mpr hb)
  · rw [Nat.card_zpowers,Nat.card_zpowers,MulEquiv.orderOf_eq]
  · exact zpowers_le.mpr ((inferInstance : C.Normal).conj_mem b hb x)

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma commute_cyclic_normal (h : Good G) (C : Subgroup G) [IsCyclic C] [C.Normal]
    (hp : p.Prime) {x : G} (hx : orderOf x = p) (hd : Nat.Coprime (Nat.card C) p)
    {y : G} (hy : y ∈ C) : Commute x y := by
  have hm : ⁅x,y⁆ ∈ C := by
    rw [commutatorElement_def]
    exact C.mul_mem ((inferInstance : C.Normal).conj_mem y hy x) (C.inv_mem hy)
  suffices ⁅x,y⁆ = 1 from commutatorElement_eq_one_iff_mul_comm.mp this
  by_contra he
  obtain ⟨q,k,hq,hb⟩ := prime_power_of_ne he
  have hB := C.pow_mem hm k
  have hc := norm_commute h hp hq hx hb (norm_elem_of_cyclic C hB x)
  have hy' : MulAut.conj x (y^k) = (⁅x,y⁆^k) * (y^k) := by
    rw [map_pow,conj_decomp,(commute_in hm hy).mul_pow]
  have hp' := iter_conj hc hy' p
  rw [show x^p = 1 by rw [← hx,pow_orderOf_eq_one],map_one,MulAut.one_apply] at hp'
  have hdv : orderOf (⁅x,y⁆^k) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr (by
    apply mul_right_cancel (b:=y^k)
    rw [one_mul,← hp'])
  exact hq.ne_one (hb.symm.trans ((Nat.Coprime.of_dvd_left (C.orderOf_dvd_natCard hB) hd).eq_one_of_dvd hdv))

set_option maxHeartbeats 580000 in
lemma good_exceptional [Nontrivial G] (h : Good G) : Exceptional G := by
  by_cases hd : 2 ∣ Nat.card G
  · exact even_exceptional h hd
  letI := good_zgroup h hd
  let C := _root_.commutator G
  letI : IsCyclic C := IsZGroup.isCyclic_commutator G
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd
    (mt Subgroup.index_eq_one.mp (IsZGroup.commutator_lt G).ne)
  letI : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime (Nat.card C) p :=
    Nat.Coprime.of_dvd_right hp' (IsZGroup.coprime_commutator_index G)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G:=G) p
    (by rw [← Nat.card_eq_fintype_card];exact dvd_trans hp' C.index_dvd_card)
  refine exceptional_center h hp hx (mem_center_iff.mpr fun g => ?_)
  have hm : ⁅g,x⁆ ∈ C := commutator_mem_commutator (mem_top g) (mem_top x)
  have hcom := commute_cyclic_normal h C hp hx hcop hm
  have hx' : x^p = 1 := by rw [← hx,pow_orderOf_eq_one]
  have he : MulAut.conj g (x^p) = 1 := by rw [hx',map_one]
  rw [map_pow,conj_decomp,hcom.symm.mul_pow,hx',mul_one] at he
  exact commutatorElement_eq_one_iff_mul_comm.mp (orderOf_eq_one_iff.mp
    ((Nat.Coprime.of_dvd_left (C.orderOf_dvd_natCard hm) hcop).eq_one_of_dvd
      (orderOf_dvd_iff_pow_eq_one.mpr he)))

open scoped Classical in
lemma strongly_of_good (h : Good G) : StronglyExceptional G := by
  intro H he
  letI := H.nontrivial_iff_ne_bot.mpr he
  exact good_exceptional (h.sub H)

end NumberField.PrimePairs
namespace NumberField

set_option maxHeartbeats 580000 in
theorem stronglyExceptional_iff_no_noncyclic_subgroup_order_mul_primes
    (G : Type*) [Group G] [Fintype G] :
    StronglyExceptional G ↔
      ¬ ∃ (H : Subgroup G) (p q : ℕ),
        p.Prime ∧ q.Prime ∧ Nat.card H = p * q ∧ ¬ IsCyclic H := by
  constructor
  · rintro hg ⟨H,p,q,hp,hq,hc,hn⟩
    exact hn (isCyclic_subgroup_of_order_mul_primes_of_stronglyExceptional hg H p q hp hq hc)
  · intro h
    apply PrimePairs.strongly_of_good
    intro H p q hp hq hc
    exact of_not_not fun hn => h ⟨H,p,q,hp,hq,hc,hn⟩

end NumberField
