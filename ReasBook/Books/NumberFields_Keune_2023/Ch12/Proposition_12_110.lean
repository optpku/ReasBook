/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Quotient
public import NumberFields_Keune_2023.Ch12.Proposition_12_110_NormImage
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Proposition 12.48 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v w

namespace Metacyclic

theorem nonempty_addEquiv_quotient_fixedBy_pow {R : Type u} [CommRing R] {G : Type v} [Group G]
    [Fintype G] (B : Rep.{w} R G) {p g : ℕ} {σ ρ : G} (hp : p.Prime)
    (hg : IsPrimitiveRoot (g : ZMod p) (p - 1)) (hσ : orderOf σ = p) (hρ : orderOf ρ = p - 1)
    (hrel : ρ * σ * ρ⁻¹ = σ ^ g) (hgen : Subgroup.closure ({σ, ρ} : Set G) = ⊤)
    (hunit : IsUnit (p : R)) :
    Nonempty (B.V ⧸ Representation.fixedBy B.ρ σ ≃+
      (Fin (p - 1) → Representation.normImageQuotient B.ρ (Subgroup.zpowers ρ) ⊤)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hs : 1*(p-1) = p-1 := one_mul _
  have hr : ρ*σ*ρ⁻¹ = σ^(g^1) := by simpa using hrel
  obtain ⟨hd,hx⟩ := NFMeta.decomp B.ρ hσ hunit
  obtain ⟨f⟩ := (NFMeta.split _ _ hd hx).1
  obtain ⟨l⟩ := NFMeta.equiv_Y B.ρ hg hs hσ hρ hr hunit
  obtain ⟨e⟩ := NFMeta.norm_quot B.ρ hg hs hσ hρ hr hgen hunit
  let c : ↥(NFMeta.W B.ρ σ) ≃+ (Fin 1 → NFMeta.W B.ρ σ) :=
    { toFun := fun x _ => x
      invFun := fun a => a 0
      left_inv := fun _ => rfl
      right_inv := fun a => funext (fun i => congrArg a (Subsingleton.elim _ _))
      map_add' := fun _ _ => rfl }
  exact ⟨f.symm.trans (c.trans (l.trans (AddEquiv.piCongrRight (fun _ => e))))⟩

theorem nonempty_addEquiv_quotient_fixedBy_pow_zLocalizationAway {G : Type v} [Group G]
    [Fintype G] {p g : ℕ} {σ ρ : G} (hp : p.Prime)
    (hg : IsPrimitiveRoot (g : ZMod p) (p - 1)) (hσ : orderOf σ = p) (hρ : orderOf ρ = p - 1)
    (hrel : ρ * σ * ρ⁻¹ = σ ^ g) (hgen : Subgroup.closure ({σ, ρ} : Set G) = ⊤)
    (B : Rep.{w} (Localization.Away ((p : ℕ) : ℤ)) G) :
    Nonempty (B.V ⧸ Representation.fixedBy B.ρ σ ≃+
      (Fin (p - 1) → Representation.normImageQuotient B.ρ (Subgroup.zpowers ρ) ⊤)) := by
  apply nonempty_addEquiv_quotient_fixedBy_pow B hp hg hσ hρ hrel hgen
  simpa using (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p:ℤ)) (p:ℤ))

theorem normImage_top_le_normImage_zpowers {R : Type u} [CommRing R] {G : Type v} [Group G]
    [Fintype G] (B : Rep.{w} R G) {p g : ℕ} {σ ρ : G} (hp : p.Prime)
    (hg : IsPrimitiveRoot (g : ZMod p) (p - 1)) (hσ : orderOf σ = p) (hρ : orderOf ρ = p - 1)
    (hrel : ρ * σ * ρ⁻¹ = σ ^ g) (hgen : Subgroup.closure ({σ, ρ} : Set G) = ⊤) :
    Representation.normImage B.ρ ⊤ ≤ Representation.normImage B.ρ (Subgroup.zpowers ρ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hc := NFMeta.complement (one_mul (p-1)) hσ hρ hrel hgen
  rw [NFMeta.norm_image,NFMeta.norm_image]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(NFMeta.trace_product B.ρ hc x).symm⟩

end Metacyclic
