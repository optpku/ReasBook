/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Kernel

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

variable {g : ℕ} {σ τ : G}
    (hg : IsPrimitiveRoot (g : ZMod p) (p - 1)) (hs : s * q = p - 1)
    (ho : orderOf σ = p) (ht : orderOf τ = q) (hr : τ * σ * τ⁻¹ = σ ^ (g ^ s))
    (hgen : closure ({σ, τ} : Set G) = ⊤) (hu : IsUnit (p : R))

set_option maxHeartbeats 1200000 in
lemma view (A H K : Submodule R V) (ha : A ≤ H) (hd : ∀ x ∈ A, x ∈ K → x = (0 : V))
    (hs : ∀ x ∈ H, ∃ y ∈ A, x - y ∈ K) :
    Nonempty (↥A ≃+ ↥(H.map K.mkQ)) := by
  let f : A →ₗ[R] H.map K.mkQ :=
    (K.mkQ.comp A.subtype).codRestrict _ fun x => ⟨x,ha x.property,rfl⟩
  refine ⟨(LinearEquiv.ofBijective f ⟨?_,?_⟩).toAddEquiv⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    exact Subtype.ext (hd _ x.property ((Submodule.Quotient.mk_eq_zero K).mp (congrArg Subtype.val hx)))
  · rintro ⟨_,x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hs x hx
    refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
    exact (sub_eq_zero.mp ((map_sub K.mkQ x y).symm.trans
      ((Submodule.Quotient.mk_eq_zero K).mpr he))).symm

set_option maxHeartbeats 1200000 in
include hg hs ho ht hr hgen hu in
lemma norm_quot :
    Nonempty (↥(Y B σ τ) ≃+ ↥(B.normImageQuotient (zpowers τ) ⊤)) := by
  have hc := complement hs ho ht hr hgen
  obtain ⟨hd,hx⟩ := decomp B ho hu
  apply view _ _ _ (Y_in_norm B hg hs ho ht hr)
  · rw [norm_image]
    rintro _ h ⟨x,rfl⟩
    exact hd _ (fun g => tr_top B g x) h.1
  · rw [norm_image,norm_image]
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,h⟩ := hx x
    refine ⟨_,tr_to_Y B hr _ h,(↑(hu.unit⁻¹) : R) • y,?_⟩
    rw [trace_product B hc,map_smul,tr_of_fixed B hy,ho,smul_smul,hu.val_inv_mul,one_smul,
      map_sub,sub_sub_cancel]

end NFMeta
