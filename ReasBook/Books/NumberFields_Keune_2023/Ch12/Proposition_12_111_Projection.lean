/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Quotient
public import NumberFields_Keune_2023.Ch12.Proposition_12_111_FixedPointQuotient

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
lemma mod_split (K U I : Submodule R V) (hi : I ≤ K) (hd : ∀ x ∈ K, x ∈ U → x = (0 : V))
    (hs : ∀ x : V,∃ y ∈ K,x-y ∈ U) :
    Nonempty ((V ⧸ I) ≃+ ↥(K.map I.mkQ) × ↥U) := by
  obtain ⟨e⟩ := view U U I le_rfl (fun x hx h => hd x (hi h) hx)
    (fun x hx => ⟨x,hx,by simp⟩)
  have h₁ : ∀ x ∈ K.map I.mkQ,x ∈ U.map I.mkQ → x = (0:V ⧸ I) := by
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
    have hi' : b-a ∈ I := (Submodule.Quotient.mk_eq_zero I).mp
      (show I.mkQ (b-a) = 0 by rw [map_sub,h,sub_self])
    have h' := hd b (by simpa using K.add_mem (hi hi') ha) hb
    rw [← h,h',map_zero]
  have h₂ : ∀ x : V ⧸ I, ∃ y ∈ K.map I.mkQ, x-y ∈ U.map I.mkQ := by
    intro x
    obtain ⟨a,rfl⟩ := I.mkQ_surjective x
    obtain ⟨b,hb,h⟩ := hs a
    exact ⟨_,⟨b,hb,rfl⟩,_,h,map_sub _ _ _⟩
  obtain ⟨f⟩ := (split _ _ h₁ h₂).2
  exact ⟨f.trans (AddEquiv.prodCongr (AddEquiv.refl _) e.symm)⟩

end NFMeta
