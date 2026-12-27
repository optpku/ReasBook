/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_27_Principal
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public noncomputable section
namespace NumberField.NFPower
open IsLocalRing Subgroup Multiplicative
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] [IsDomain R]

lemma index_U {a : R} [Finite (R ⧸ Ideal.span {a})] : (U a).index ≠ 0 := by
  rw [U,index_ker]
  exact Nat.card_pos.ne'

set_option maxHeartbeats 1400000 in
/-- The term of degree one in the principal unit coordinate is additive modulo b. -/
lemma rel_U [IsLocalRing R] {a b : R} (ha : a ≠ 0) (hm : a ∈ maximalIdeal R)
    (hb : b ∣ a) : (U (a*b)).relIndex (U a) = Nat.card (R ⧸ Ideal.span {b}) := by
  choose c hc using fun u : U a => exists_U.mp u.property
  let r := Ideal.Quotient.mk (Ideal.span {b})
  have hz : r a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hb)
  let f : U a →* Multiplicative (R ⧸ Ideal.span {b}) :=
    { toFun := fun u => ofAdd (r (c u))
      map_one' := by
        have h : a * c 1 = 0 := by simpa using (hc 1).symm
        simp [(mul_eq_zero.mp h).resolve_left ha]
      map_mul' := by
        intro u v
        have h : c (u*v) = c u + c v + a * c u * c v := by
          apply mul_left_cancel₀ ha
          apply add_left_cancel (a := (1:R))
          rw [← hc,Subgroup.coe_mul,Units.val_mul,hc u,hc v]
          ring
        simp [h,hz] }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective y.toAdd
    have hu := perturb_unit hm t
    let u : U a := ⟨hu.unit,exists_U.mpr ⟨t,rfl⟩⟩
    have he : 1 + a * t = 1 + a * c u := hc u
    have hc' := mul_left_cancel₀ ha (add_left_cancel he)
    refine ⟨u,?_⟩
    change ofAdd (r (c u)) = y
    rw [← hc',show r t = _ from ht,ofAdd_toAdd]
  have hk : (U (a*b)).subgroupOf (U a) = f.ker := by
    ext u
    rw [mem_subgroupOf,mem_U,hc,add_sub_cancel_left,mul_dvd_mul_iff_left ha,
        MonoidHom.mem_ker]
    change b ∣ c u ↔ ofAdd (r (c u)) = ofAdd 0
    rw [ofAdd.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  rw [relIndex,hk,index_ker,MonoidHom.range_eq_top_of_surjective f hf]
  exact Nat.card_congr (Subgroup.topEquiv.toEquiv.trans toAdd)

set_option maxHeartbeats 1400000 in
lemma kernel_index {G : Type*} [CommGroup G] (H : Subgroup G) (f : G →* G)
    (hH : H.index ≠ 0) (hk : ∀ x ∈ H, f x = 1 → x = 1) (hle : H.map f ≤ H) :
    f.range.index = Nat.card f.ker * (H.map f).relIndex H := by
  have h1 : H.subgroupOf f.ker = ⊥ := by
    ext x
    rw [mem_subgroupOf,mem_bot]
    exact ⟨fun h => Subtype.ext (hk x h (MonoidHom.mem_ker.mp x.property)),
      fun h => by rw [h]; exact H.one_mem⟩
  have hd : H.relIndex (H ⊔ f.ker) = Nat.card f.ker := by
    rw [relIndex_sup_left,relIndex,h1,index_bot]
  have hc := relIndex_mul_index (show H ≤ H ⊔ f.ker from le_sup_left)
  rw [hd] at hc
  have ht := relIndex_mul_index hle
  rw [index_map,← hc] at ht
  apply mul_left_cancel₀ (show (H ⊔ f.ker).index ≠ 0 from
    ne_zero_of_dvd_ne_zero hH (index_dvd_of_le le_sup_left))
  rw [← ht]
  ac_rfl

set_option maxHeartbeats 1400000 in
lemma unit_index [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (n : ℕ)
    (hn : (n : R) ≠ 0) {π : R} (hπ : π ∈ maximalIdeal R) (h0 : π ≠ 0)
    [Finite (R ⧸ Ideal.span {n*π})] :
    (powMonoidHom n : Rˣ →* Rˣ).range.index =
      Nat.card (powMonoidHom n : Rˣ →* Rˣ).ker * Nat.card (R ⧸ Ideal.span {(n:R)}) := by
  have hp := power_image n hπ
  have hle : U (n*π*n) ≤ U (n*π) := by
    intro x hx
    exact mem_U.mpr (dvd_trans (dvd_mul_right _ _) (mem_U.mp hx))
  rw [kernel_index (U (n*π)) _ index_U (fun _ => power_kernel n hn hπ h0)
        (hp.symm ▸ hle),hp,rel_U (mul_ne_zero hn h0) ((maximalIdeal R).mul_mem_left _ hπ)
          (dvd_mul_right _ _)]

end NumberField.NFPower
