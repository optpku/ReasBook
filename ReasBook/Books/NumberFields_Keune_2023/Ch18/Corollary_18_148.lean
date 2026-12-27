/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Theorem_18_147
public import NumberFields_Keune_2023.Ch18.Definition_18_131
public import NumberFields_Keune_2023.Ch18.Notation_18_7_NontrivialSubgroups
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RepresentationTheory.Invariants

/-! # Corollary 18.78 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v w

namespace NumberField

open Representation
set_option backward.isDefEq.respectTransparency false

def primitiveCoeff {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R]
    {A : Type w} [AddCommGroup A] [Module R A] (ρ : Representation R G A) : Submodule R A :=
  ⨆ U ∈ nontrivialSubgroups G, (invariants (ρ.comp U.subtype))

theorem mem_primitiveCoeff_iff {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R]
    {A : Type w} [AddCommGroup A] [Module R A] (ρ : Representation R G A) (a : A) :
    a ∈ primitiveCoeff ρ ↔
      a ∈ Submodule.span R (⋃ U ∈ nontrivialSubgroups G, (↑(invariants (ρ.comp U.subtype)) : Set A)) := by
  simp only [Submodule.span_iUnion,Submodule.span_eq,primitiveCoeff]

open scoped Classical in
theorem invariants_le_primitiveCoeff {G : Type u} [Group G] [Fintype G] {R : Type v}
    [CommRing R] {A : Type w} [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    {U : Subgroup G} (hU : U ≠ ⊥) : (invariants (ρ.comp U.subtype)) ≤ primitiveCoeff ρ :=
  le_iSup₂_of_le U (show U ∈ nontrivialSubgroups G from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩) le_rfl

def smulLePrimitiveCoeff {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R]
    {A : Type w} [AddCommGroup A] [Module R A] (ρ : Representation R G A) (p : ℕ) : Prop :=
  Submodule.map (DistribSMul.toLinearMap R A (p : R)) (⊤ : Submodule R A) ≤ primitiveCoeff ρ

set_option maxHeartbeats 600000 in
theorem smulLePrimitiveCoeff_iff_forall_smul_mem {G : Type u} [Group G] [Fintype G]
    {R : Type v} [CommRing R] {A : Type w} [AddCommGroup A] [Module R A]
    (ρ : Representation R G A) (p : ℕ) :
    smulLePrimitiveCoeff ρ p ↔ ∀ a : A, p • a ∈ primitiveCoeff ρ :=
  by
    constructor
    · intro h a
      apply h
      exact ⟨a,Submodule.mem_top,by simp [Nat.cast_smul_eq_nsmul]⟩
    · rintro h _ ⟨a,_,rfl⟩
      simpa [Nat.cast_smul_eq_nsmul] using h a

namespace PrimePairs
variable {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R] {A : Type w}
    [AddCommGroup A] [Module R A] {p q : ℕ}

set_option maxHeartbeats 600000 in
open scoped Classical in
lemma sum_mem (ρ : Representation R G A) (a : A) (U : Subgroup G) (H : Subgroup U)
    (hH : H ≠ ⊥) :
    (∑ g ∈ Finset.univ.filter (fun g => g ∈ H), ρ (g : G) a) ∈ primitiveCoeff ρ := by
  have hm : H.map U.subtype ≠ ⊥ := by
    intro e
    apply hH
    apply bot_unique
    intro x hx
    have ho : (x:G) ∈ H.map U.subtype := ⟨x,hx,rfl⟩
    rw [e,Subgroup.mem_bot] at ho
    exact Subgroup.mem_bot.mpr (Subtype.ext ho)
  apply invariants_le_primitiveCoeff ρ hm
  rintro ⟨_,y,hy,rfl⟩
  change ρ (y : G) _ = _
  rw [map_sum]
  refine Finset.sum_bij' (fun g _ => y*g) (fun g _ => y⁻¹*g) ?_ ?_ ?_ ?_ ?_
  · exact fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.mul_mem hy (Finset.mem_filter.mp hg).2⟩
  · exact fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.mul_mem (H.inv_mem hy) (Finset.mem_filter.mp hg).2⟩
  · exact fun g _ => inv_mul_cancel_left y g
  · exact fun g _ => mul_inv_cancel_left y g
  · intro g _
    rw [Subgroup.coe_mul,map_mul]
    rfl

open Subgroup

set_option maxHeartbeats 600000 in
open scoped Classical in
lemma pair_smul (ρ : Representation R G A) (U : Subgroup G)
    (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p) (hn : Nat.card U = p * q)
    (ha : ¬ IsCyclic U) : smulLePrimitiveCoeff ρ p := by
  apply (smulLePrimitiveCoeff_iff_forall_smul_mem ρ p).mpr
  intro a
  obtain ⟨C,hC⟩ := group_of_order (G:=U) hp (by rw [hn];exact dvd_mul_right p q)
  letI := normal_large hp hq hle hn C hC
  let f (g : U) := ρ (g : G) a
  let S (H : Subgroup U) : A := ∑ g ∈ Finset.univ.filter (fun g => g ∈ H), f g
  let T := Finset.univ.filter fun g => g ∉ C
  have hm : ∀ g ∈ T, zpowers g ∈ lines C q := by
    intro g hg
    have ht := (Finset.mem_filter.mp hg).2
    exact mem_lines.mpr ⟨fun e => ht (e ▸ mem_zpowers _),
      (Nat.card_zpowers g).trans (outside hp hq hn ha C hC ht)⟩
  have hs (H : Subgroup U) (hH : H ∈ lines C q) :
      (∑ g ∈ T.filter (fun g => zpowers g = H), f g) = S H - a := by
    have he : T.filter (fun g => zpowers g = H) = (Finset.univ.filter fun g => g ∈ H).erase 1 := by
      ext g
      simpa only [T,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and]
        using outside_iff hp hq hC hH g
    rw [he, Finset.sum_erase_eq_sub (by simp),show f 1 = a by simp [f]]
  have hh := Finset.sum_fiberwise_of_maps_to hm f
  rw [Finset.sum_congr rfl hs,Finset.sum_sub_distrib,Finset.sum_const,lines_card hp hq hn ha C hC] at hh
  have ht : S C + ∑ g ∈ T, f g = S ⊤ := by
    simp only [S,T,Finset.sum_filter_add_sum_filter_not,Subgroup.mem_top,Finset.filter_true]
  have eq : p • a = (S C + ∑ H ∈ lines C q, S H) - S ⊤ := by
    rw [← ht,← hh]
    abel
  rw [eq]
  apply (primitiveCoeff ρ).sub_mem
  · apply (primitiveCoeff ρ).add_mem
    · exact sum_mem ρ a U C (fun e => hp.ne_one (hC.symm.trans (by rw [e,card_bot])))
    · apply Submodule.sum_mem
      exact fun H hH => sum_mem ρ a U H (fun e => hq.ne_one
        ((mem_lines.mp hH).2.symm.trans (by rw [e,card_bot])))
  · apply sum_mem
    intro e
    have hcard : Nat.card U = 1 := by rw [← card_top,e,card_bot]
    rw [hn] at hcard
    have := hp.two_le
    have := hq.two_le
    nlinarith

end PrimePairs

set_option maxHeartbeats 600000 in
theorem nonStronglyExceptional_eq_primitiveCoeff_or_prime_smul_le
    {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R] {A : Type w}
    [AddCommGroup A] [Module R A] (ρ : Representation R G A) (hG : ¬ StronglyExceptional G) :
    primitiveCoeff ρ = ⊤ ∨ ∃ p : ℕ, p.Prime ∧ smulLePrimitiveCoeff ρ p :=
  by
    obtain ⟨U,p,q,hp,hq,hn,hU⟩ := of_not_not (mt
      (stronglyExceptional_iff_no_noncyclic_subgroup_order_mul_primes G).mpr hG)
    right
    rcases le_total q p with h|h
    · exact ⟨p,hp,PrimePairs.pair_smul ρ U hp hq h hn hU⟩
    · exact ⟨q,hq,PrimePairs.pair_smul ρ U hq hp h (hn.trans (mul_comm _ _)) hU⟩

set_option maxHeartbeats 600000 in
theorem prime_unique_of_smul_le_primitiveCoeff
    {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R] {A : Type w}
    [AddCommGroup A] [Module R A] (ρ : Representation R G A) (hG : ¬ StronglyExceptional G)
    (hA : primitiveCoeff ρ ≠ ⊤) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpA : smulLePrimitiveCoeff ρ p) (hqA : smulLePrimitiveCoeff ρ q) : p = q :=
  by
    by_contra hne
    apply hA
    apply top_unique
    intro a _
    have h1 : (1:ℤ) = (p.gcdA q)*(p:ℤ) + (p.gcdB q)*(q:ℤ) := by
      have e := Nat.gcd_eq_gcd_ab p q
      rw [((Nat.coprime_primes hp hq).mpr hne).gcd_eq_one,Nat.cast_one] at e
      rw [mul_comm _ (p:ℤ),mul_comm _ (q:ℤ)]
      exact e
    rw [← one_smul ℤ a,h1,add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul]
    exact (primitiveCoeff ρ).add_mem
      (zsmul_mem ((smulLePrimitiveCoeff_iff_forall_smul_mem ρ p).mp hpA a) _)
      (zsmul_mem ((smulLePrimitiveCoeff_iff_forall_smul_mem ρ q).mp hqA a) _)

end NumberField
