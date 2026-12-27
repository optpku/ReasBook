/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Remark_18_146
public import NumberFields_Keune_2023.Ch18.Proposition_18_145_Exceptional
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Pointwise ArithmeticFunction.Moebius commutatorElement
open Subgroup
namespace NumberField.PrimePairs
universe u
set_option backward.isDefEq.respectTransparency false
variable {G : Type u} [Group G] [Fintype G] {p q : ℕ}

def Good (G : Type u) [Group G] : Prop :=
  ∀ (H : Subgroup G) (p q : ℕ), p.Prime → q.Prime → Nat.card H = p*q → IsCyclic H

lemma Good.sub (h : Good G) (H : Subgroup G) : Good H := by
  intro U p q hp hq hc
  let e := U.equivMapOfInjective H.subtype H.subtype_injective
  have he := h (U.map H.subtype) p q hp hq ((Nat.card_congr e.toEquiv).symm.trans hc)
  exact e.isCyclic.mpr he

set_option maxHeartbeats 580000 in
lemma sup_card {A B : Subgroup G} (h : A ≤ normalizer B) (hd : Disjoint A B) :
    Nat.card (↥(A ⊔ B : Subgroup G)) = Nat.card A * Nat.card B := by
  let f : A × B → (A ⊔ B : Subgroup G) := fun x =>
    ⟨x.1 * x.2, Subgroup.mul_mem _ ((show A ≤ A ⊔ B from le_sup_left) x.1.2)
      ((show B ≤ A ⊔ B from le_sup_right) x.2.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ e => mul_injective_of_disjoint hd (congrArg Subtype.val e)
    · rintro ⟨x,hx⟩
      rw [← SetLike.mem_coe,coe_mul_of_left_le_normalizer_right A B h] at hx
      obtain ⟨a,ha,b,hb,he⟩ := hx
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_prod A B)

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma cyclic_unique [IsCyclic G] {A B : Subgroup G} (hc : Nat.card A = Nat.card B) : A = B := by
  have h (H : Subgroup G) :
      (Finset.univ.filter fun x => x ∈ H) = (Finset.univ.filter fun x : G => x ^ Nat.card H = 1) := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard (Finset.mem_filter.mp hx).2)⟩
    · refine (IsCyclic.card_pow_eq_one_le Nat.card_pos).trans ?_
      rw [← Finset.card_subtype,Finset.subtype_univ,Finset.card_univ]
      exact Nat.card_eq_fintype_card.le
  have hh := h A
  rw [hc,← h B] at hh
  ext x
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using Finset.ext_iff.mp hh x

open scoped Classical in
lemma common_unique {A B H : Subgroup G} [IsCyclic H] (ha : A ≤ H) (hb : B ≤ H)
    (hc : Nat.card A = Nat.card B) : A = B := by
  have hh : A.subgroupOf H = B.subgroupOf H :=
    cyclic_unique ((Nat.card_congr (subgroupOfEquivOfLe ha).toEquiv).trans
      (hc.trans (Nat.card_congr (subgroupOfEquivOfLe hb).toEquiv).symm))
  rwa [subgroupOf_inj,inf_eq_left.mpr ha,inf_eq_left.mpr hb] at hh

open scoped Classical in
lemma prime_disjoint {A B : Subgroup G} (hp : p.Prime) (hq : q.Prime)
    (ha : Nat.card A = p) (hb : Nat.card B = q) (h : A ≠ B) : Disjoint A B := by
  refine Subgroup.disjoint_def.mpr fun {x} hx hy => ?_
  by_contra he
  exact h ((sub_gen A hp ha he hx).symm.trans (sub_gen B hq hb he hy))

open scoped Classical in
lemma normalized_prime (h : Good G) {A B : Subgroup G} (hp : p.Prime) (hq : q.Prime)
    (ha : Nat.card A = p) (hb : Nat.card B = q) (hn : A ≤ normalizer B) :
    IsCyclic (↥(A ⊔ B : Subgroup G)) := by
  by_cases he : A = B
  · letI : Fact p.Prime := ⟨hp⟩
    rw [← he,sup_idem]
    exact isCyclic_of_prime_card ha
  apply h _ p q hp hq
  rw [sup_card hn (prime_disjoint hp hq ha hb he),ha,hb]

lemma central_normalizes {A : Subgroup G} (h : A ≤ center G) (B : Subgroup G) :
    A ≤ normalizer B := by
  intro a ha b
  rw [← mem_center_iff.mp (h ha) b,mul_inv_cancel_right]

set_option maxHeartbeats 580000 in
lemma cyclic_sup {A B : Subgroup G} [IsCyclic A] [IsCyclic B] (h : A ≤ center G)
    (hc : Nat.Coprime (Nat.card A) (Nat.card B)) : IsCyclic ↥(A ⊔ B : Subgroup G) := by
  obtain ⟨a,ha⟩ := cyclic_generator A
  obtain ⟨b,hb⟩ := cyclic_generator B
  have hm : a ∈ A := ha ▸ mem_zpowers a
  have hm' : b ∈ B := hb ▸ mem_zpowers b
  have e : Commute a b := (mem_center_iff.mp (h hm) b).symm
  have ha' : orderOf a = Nat.card A := by rw [← Nat.card_zpowers,ha]
  have hb' : orderOf b = Nat.card B := by rw [← Nat.card_zpowers,hb]
  let x : (A ⊔ B : Subgroup G) := ⟨a*b,(A ⊔ B : Subgroup G).mul_mem
    ((show A ≤ A ⊔ B from le_sup_left) hm) ((show B ≤ A ⊔ B from le_sup_right) hm')⟩
  apply isCyclic_of_orderOf_eq_card x
  rw [← orderOf_submonoid x,sup_card (central_normalizes h B) (disjoint_of_coprime_natCard hc)]
  exact (e.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [ha',hb'])).trans (by rw [ha',hb'])

set_option maxHeartbeats 580000 in
lemma sub_of_dvd {H : Subgroup G} [IsCyclic H] {d : ℕ} (hd : 0 < d) (hdv : d ∣ Nat.card H) :
    ∃ B : Subgroup G, B ≤ H ∧ Nat.card B = d := by
  obtain ⟨x,hx⟩ := cyclic_generator H
  have ho : orderOf x = Nat.card H := by rw [← Nat.card_zpowers,hx]
  obtain ⟨k,hk⟩ := hdv
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => by
    have h0 : 0 < Nat.card H := Nat.card_pos
    rw [hk,e,mul_zero] at h0
    omega)
  refine ⟨zpowers (x^k),zpowers_le.mpr (H.pow_mem (hx ▸ mem_zpowers _) k),?_⟩
  rw [Nat.card_zpowers,orderOf_pow_of_dvd hk0.ne' (by rw [ho,hk];exact dvd_mul_left k d),
    ho,hk,Nat.mul_div_cancel _ hk0]

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma central_cancel (hp : p.Prime) (A : Subgroup G) (ha : Nat.card A = p)
    (hu : UniqueSubgroupOfOrder G p A) (hc : A ≤ center G) : Exceptional G := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsCyclic A := isCyclic_of_prime_card ha
  let S := Finset.univ.filter fun J : Subgroup G => IsCyclic J
  let T := S.filter fun J : Subgroup G => ¬ p ∣ Nat.card J
  let U := S.filter fun J : Subgroup G => p ∣ Nat.card J
  let f (J : Subgroup G) := A ⊔ J
  have ht (J : Subgroup G) (h : J ∈ T) : IsCyclic (f J) ∧ Nat.card (f J) = p * Nat.card J := by
    obtain ⟨hj,hd⟩ := Finset.mem_filter.mp h
    letI := (Finset.mem_filter.mp hj).2
    have hx : Nat.Coprime (Nat.card A) (Nat.card J) := by
      rw [ha,hp.coprime_iff_not_dvd];exact hd
    refine ⟨cyclic_sup hc hx,?_⟩
    unfold f
    rw [sup_card (central_normalizes hc J) (disjoint_of_coprime_natCard hx),ha]
  have hinj : Set.InjOn f T := by
    intro J hj K hk e
    letI := (ht J hj).1
    apply common_unique (show J ≤ f J from le_sup_right) (show K ≤ f J by rw [e]; exact le_sup_right)
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← (ht J hj).2,e,(ht K hk).2]
  have he : ∑ J ∈ T.image f, (μ (Nat.card J) : ℤ) = ∑ J ∈ U, μ (Nat.card J) := by
    apply Finset.sum_subset
    · intro H h
      obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ht J hj).1⟩,
        by rw [(ht J hj).2];exact dvd_mul_right _ _⟩
    · intro H hH hn
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hH
      letI := (Finset.mem_filter.mp hs).2
      apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      intro hsf
      obtain ⟨B,hb,he⟩ := sub_of_dvd hp.pos hd
      have hl : A ≤ H := hu B he ▸ hb
      obtain ⟨d,hc'⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun e => by
        have hh : 0 < Nat.card H := Nat.card_pos
        rw [hc',e,mul_zero] at hh;omega)
      obtain ⟨J,hj,he'⟩ := sub_of_dvd (H:=H) hd0 (by rw [hc'];exact dvd_mul_left d p)
      have hj' : J ∈ T := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · exact (subgroupOfEquivOfLe hj).isCyclic.mp inferInstance
        · rw [he']
          exact fun h => hp.ne_one (Nat.isUnit_iff.mp
            (hsf p (by rw [hc']; exact Nat.mul_dvd_mul_left _ h)))
      apply hn
      refine Finset.mem_image.mpr ⟨J,hj',eq_of_le_of_card_ge (sup_le hl hj) ?_⟩
      rw [(ht J hj').2,he',hc']
  unfold Exceptional trivialNormCoeff
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun J : Subgroup G => p ∣ Nat.card J)]
  change (∑ J ∈ U, μ (Nat.card J)) + (∑ J ∈ T, μ (Nat.card J)) = 0
  rw [← he, Finset.sum_image hinj,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun J hj => ?_
  have hcop := hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hj).2
  rw [(ht J hj).2,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hp,neg_one_mul,neg_add_cancel]

lemma commute_in {H : Subgroup G} [IsCyclic H] {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    Commute a b :=
  congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : H) ⟨b,hb⟩)

lemma norm_commute (h : Good G) {a b : G} (hp : p.Prime) (hq : q.Prime)
    (ha : orderOf a = p) (hb : orderOf b = q) (hn : a ∈ normalizer (zpowers b)) :
    Commute a b := by
  letI := normalized_prime h hp hq ((Nat.card_zpowers a).trans ha)
    ((Nat.card_zpowers b).trans hb) (zpowers_le.mpr hn)
  exact commute_in (H:=zpowers a ⊔ zpowers b)
    ((show zpowers a ≤ zpowers a ⊔ zpowers b from le_sup_left) (mem_zpowers a))
    ((show zpowers b ≤ zpowers a ⊔ zpowers b from le_sup_right) (mem_zpowers b))

lemma unique_of_center (h : Good G) (hp : p.Prime) (A : Subgroup G) (ha : Nat.card A = p)
    (hc : A ≤ center G) : UniqueSubgroupOfOrder G p A := by
  intro B hb
  letI := normalized_prime h hp hp ha hb (central_normalizes hc B)
  exact common_unique (H:=A ⊔ B) le_sup_right le_sup_left (hb.trans ha.symm)

lemma exceptional_center (h : Good G) (hp : p.Prime) {x : G} (hx : orderOf x = p)
    (hc : x ∈ center G) : Exceptional G :=
  central_cancel hp (zpowers x) ((Nat.card_zpowers x).trans hx)
    (unique_of_center h hp _ ((Nat.card_zpowers x).trans hx) (zpowers_le.mpr hc))
    (zpowers_le.mpr hc)

lemma prime_power_of_ne {x : G} (hx : x ≠ 1) :
    ∃ (q k : ℕ), q.Prime ∧ orderOf (x^k) = q := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx)
  exact ⟨q,_,hq,orderOf_pow_orderOf_div (orderOf_pos x).ne' hd⟩

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma involution_unique (h : Good G) {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2) :
    x = y := by
  have hinv {z : G} (hz : orderOf z = 2) : z⁻¹ = z :=
    (mul_eq_one_iff_eq_inv.mp (by rw [← sq,← hz,pow_orderOf_eq_one])).symm
  by_contra hne
  let z := x*y
  have hz : z ≠ 1 := fun e => hne ((mul_eq_one_iff_eq_inv.mp e).trans (hinv hy))
  have hz' : MulAut.conj x z = z⁻¹ := by
    simp only [z,MulAut.conj_apply, mul_inv_rev,hinv hy,hinv hx,← mul_assoc,← sq,
      show x^2 = 1 by rw [← hx,pow_orderOf_eq_one],one_mul]
  obtain ⟨q,k,hq,hb⟩ := prime_power_of_ne hz
  have hn : x ∈ normalizer (zpowers (z^k)) := by
    rw [mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    change zpowers (MulAut.conj x (z^k)) = _
    rw [map_pow,hz',inv_pow,zpowers_inv]
  have hcom := norm_commute h Nat.prime_two hq hx hb hn
  have hi : z^k = (z^k)⁻¹ := by
    calc
      z^k = MulAut.conj x (z^k) := by rw [MulAut.conj_apply,hcom.eq,mul_inv_cancel_right]
      _ = _ := by rw [map_pow,hz',inv_pow]
  have hb2 : orderOf (z^k) = 2 := by
    apply (Nat.prime_dvd_prime_iff_eq (hb.symm ▸ hq) Nat.prime_two).mp
    rw [orderOf_dvd_iff_pow_eq_one,sq]
    exact mul_eq_one_iff_eq_inv.mpr hi
  letI := normalized_prime h Nat.prime_two hq ((Nat.card_zpowers x).trans hx)
    ((Nat.card_zpowers (z^k)).trans hb) (zpowers_le.mpr hn)
  have he : zpowers x = zpowers (z^k) :=
    common_unique (H:=zpowers x ⊔ zpowers (z^k)) le_sup_left le_sup_right
      (by rw [Nat.card_zpowers,Nat.card_zpowers,hx,hb2])
  have hl : zpowers x ≤ zpowers z := by
    rw [he]; exact zpowers_le.mpr ((zpowers z).pow_mem (mem_zpowers z) _)
  have hl' : zpowers y ≤ zpowers z := by
    apply zpowers_le.mpr
    simpa only [z,inv_mul_cancel_left] using
      (zpowers z).mul_mem ((zpowers z).inv_mem (hl (mem_zpowers x))) (mem_zpowers z)
  have he' := common_unique hl hl' (by rw [Nat.card_zpowers,Nat.card_zpowers,hx,hy])
  have hm : y ∈ zpowers x := he' ▸ mem_zpowers y
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hm)
  rw [← pow_mod_orderOf,hx] at hy hne
  rcases Nat.mod_two_eq_zero_or_one n with e|e
  · simp [e] at hy
  · simp [e] at hne

lemma even_exceptional (h : Good G) (hd : 2 ∣ Nat.card G) : Exceptional G := by
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G:=G) 2 (by rwa [← Nat.card_eq_fintype_card])
  refine exceptional_center h Nat.prime_two hx (mem_center_iff.mpr fun y => ?_)
  have he := involution_unique h (((MulAut.conj y).orderOf_eq x).trans hx) hx
  rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at he

end NumberField.PrimePairs
