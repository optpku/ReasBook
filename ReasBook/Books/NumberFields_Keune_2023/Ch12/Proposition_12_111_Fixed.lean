/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_111_Projection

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
include hg hs ho ht hr hgen hu in
lemma fixed_power (hq : IsUnit (q : R)) :
    Nonempty ((Fin s → W B σ) ≃+ (Fin (p-1) → B.fixedByQuotient τ)) := by
  obtain ⟨f⟩ := equiv_Y B hg hs ho ht hr hu
  obtain ⟨hd,hx⟩ := decomp B ho hu
  have hc := complement hs ho ht hr hgen
  have h : Nonempty (↥(Y B σ τ) ≃+ ↥(B.fixedByQuotient τ)) := by
    apply view _ _ _ (show Y B σ τ ≤ B.fixedBy τ from inf_le_right)
    · exact fun a ha h => hd _ (fun g => h g.val) ha.1
    · intro a ha
      let b := (↑(hq.unit⁻¹) : R) • a
      have hb : traceH B (zpowers τ) b = a := by
        unfold b
        rw [map_smul,tr_of_fixed B ha,ht,smul_smul,hq.val_inv_mul,one_smul]
      obtain ⟨y,hy,hw⟩ := hx b
      refine ⟨_,tr_to_Y B hr _ hw,?_⟩
      have he : a - traceH B (zpowers τ) (b-y) = traceH B ⊤ ((↑(hu.unit⁻¹) : R) • y) := by
        rw [trace_product B hc,map_smul,tr_of_fixed B hy,ho,smul_smul,hu.val_inv_mul,
          one_smul,map_sub,hb,sub_sub_cancel]
      rw [he]
      exact fun g => tr_top B g _
  obtain ⟨e⟩ := h
  exact ⟨f.trans (AddEquiv.piCongrRight (fun _ => e))⟩

set_option maxHeartbeats 1200000 in
lemma assemble {X Z H : Type w} [AddCommGroup X] [AddCommGroup Z] [AddCommGroup H]
    (e : X ≃+ Z × V) (f : (Fin s → V) ≃+ (Fin (p - 1) → H)) :
    Nonempty ((Fin s → X) ≃+ ((Fin s → Z) × (Fin (p-1) → H))) := by
  let l : (Fin s → Z × V) ≃+ ((Fin s → Z) × (Fin s → V)) :=
    { toFun := fun a => (fun j => (a j).1,fun j => (a j).2)
      invFun := fun a j => (a.1 j,a.2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨(AddEquiv.piCongrRight (fun _ => e)).trans
    (l.trans (AddEquiv.prodCongr (AddEquiv.refl _) f))⟩

end NFMeta
