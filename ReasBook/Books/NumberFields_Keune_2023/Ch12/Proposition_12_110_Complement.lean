/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_NormImage
public import Mathlib.GroupTheory.Complement
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section
universe u v w
namespace NFMeta
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Finset
variable {p q s : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {V : Type w}
    [AddCommGroup V] [Module R V]

open Subgroup
open scoped Pointwise
variable {G : Type v} [Group G] [Fintype G] (B : Representation R G V)

lemma normalizes {σ τ : G} {c : ℕ} (hr : τ * σ * τ⁻¹ = σ ^ c) :
    zpowers τ ≤ normalizer (zpowers σ) := by
  apply zpowers_le.mpr
  rw [mem_normalizer_iff_map_conj_eq]
  refine eq_of_le_of_card_ge ?_ (Nat.card_congr ((zpowers σ).equivMapOfInjective
    (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective).toEquiv).le
  rw [MonoidHom.map_zpowers,zpowers_le]
  change τ*σ*τ⁻¹ ∈ _
  rw [hr]
  exact pow_mem (mem_zpowers _) _

set_option maxHeartbeats 1200000 in
lemma complement {σ τ : G} {c : ℕ} (hs : s * q = p - 1) (ho : orderOf σ = p)
    (ht : orderOf τ = q) (hr : τ * σ * τ⁻¹ = σ ^ c) (hg : closure ({σ, τ} : Set G) = ⊤) :
    (zpowers τ).IsComplement' (zpowers σ) := by
  have hp := (Fact.out : p.Prime)
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · apply disjoint_of_coprime_natCard
    simp only [Nat.card_eq_fintype_card,Fintype.card_zpowers,ho,ht]
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h' : p ∣ p-1 := hs ▸ dvd_mul_of_dvd_right h s
    exact hp.not_dvd_one (by
      have hd := Nat.dvd_sub (dvd_refl p) h'
      rwa [show p-(p-1)=1 by have := hp.pos;omega] at hd)
  · have h : zpowers τ ⊔ zpowers σ = ⊤ := by
      apply top_unique
      rw [← hg,closure_le]
      rintro x (h|h)
      · subst x;exact (le_sup_right : zpowers σ ≤ zpowers τ ⊔ zpowers σ) (mem_zpowers _)
      · rw [Set.mem_singleton_iff] at h;subst x
        exact (le_sup_left : zpowers τ ≤ zpowers τ ⊔ zpowers σ) (mem_zpowers _)
    rw [← coe_mul_of_left_le_normalizer_right _ _ (normalizes hr),h,coe_top]

open scoped Classical in
def traceH (H : Subgroup G) := Representation.norm (B.comp H.subtype)
open scoped Classical in
lemma trace_apply (H : Subgroup G) (x : V) : traceH B H x = ∑ h : H,B h x := by
  classical
  unfold traceH Representation.norm
  rw [LinearMap.sum_apply]
  rfl

open scoped Classical in
lemma norm_image (H : Subgroup G) : B.normImage H = LinearMap.range (traceH B H) := by
  classical
  unfold Representation.normImage traceH MonoidAlgebra.normElementMap Representation.norm
  rw [map_sum]
  simp_rw [Representation.asAlgebraHom_single_one]
  rfl

set_option maxHeartbeats 1200000 in
open scoped Classical in
lemma trace_product {H K : Subgroup G} (h : H.IsComplement' K) (x : V) :
    traceH B ⊤ x = traceH B H (traceH B K x) := by
  classical
  let e : H × K ≃ G := Equiv.ofBijective _ h
  rw [trace_apply,trace_apply,trace_apply]
  have he : ∑ g : (⊤ : Subgroup G),B g x = ∑ g : G,B g x :=
    Equiv.sum_comp (Subgroup.topEquiv.toEquiv) (fun g => B g x)
  rw [he,← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (fun f : Module.End R V => f x) (map_mul B a.val b.val)

end NFMeta
