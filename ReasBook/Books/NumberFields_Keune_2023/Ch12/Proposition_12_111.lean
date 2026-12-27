/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_111_Fixed
public import NumberFields_Keune_2023.Ch12.Proposition_12_111_FixedPointQuotient
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Proposition 12.49 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v w

namespace Metacyclic

theorem nonempty_addEquiv_pow_fixedBy_prod_fixedByQuotient {R : Type u} [CommRing R]
    {G : Type v} [Group G] [Fintype G] (A : Rep.{w} R G) {p q s g : ℕ} {σ τ : G} (hp : p.Prime)
    (hq1 : q ≠ 1) (hs : s * q = p - 1) (hg : IsPrimitiveRoot (g : ZMod p) (p - 1))
    (hσ : orderOf σ = p) (hτ : orderOf τ = q) (hrel : τ * σ * τ⁻¹ = σ ^ (g ^ s))
    (hgen : Subgroup.closure ({σ, τ} : Set G) = ⊤) (hunitp : IsUnit (p : R))
    (hunitq : IsUnit (q : R)) :
    Nonempty ((Fin s → A.V) ≃+
      ((Fin s → Representation.fixedBy A.ρ σ) ×
        (Fin (p - 1) → Representation.fixedByQuotient A.ρ τ))) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,hx⟩ := NFMeta.decomp A.ρ hσ hunitp
  obtain ⟨f⟩ := NFMeta.fixed_power A.ρ hg hs hσ hτ hrel hgen hunitp hunitq
  obtain ⟨e⟩ := (NFMeta.split _ _ hd hx).2
  exact NFMeta.assemble e f

theorem nonempty_addEquiv_quotientInvariants_pow_fixedByQuotient {R : Type u} [CommRing R]
    {G : Type v} [Group G] [Fintype G] (A : Rep.{w} R G) {p q s g : ℕ} {σ τ : G} (hp : p.Prime)
    (hq1 : q ≠ 1) (hs : s * q = p - 1) (hg : IsPrimitiveRoot (g : ZMod p) (p - 1))
    (hσ : orderOf σ = p) (hτ : orderOf τ = q) (hrel : τ * σ * τ⁻¹ = σ ^ (g ^ s))
    (hgen : Subgroup.closure ({σ, τ} : Set G) = ⊤) (hunitp : IsUnit (p : R))
    (hunitq : IsUnit (q : R)) :
    Nonempty ((Fin s → A.V ⧸ A.ρ.invariants) ≃+
      ((Fin s → Representation.fixedByQuotient A.ρ σ) ×
        (Fin (p - 1) → Representation.fixedByQuotient A.ρ τ))) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,hx⟩ := NFMeta.decomp A.ρ hσ hunitp
  obtain ⟨f⟩ := NFMeta.fixed_power A.ρ hg hs hσ hτ hrel hgen hunitp hunitq
  have hi : A.ρ.invariants ≤ A.ρ.fixedBy σ := fun _ h g => h g.val
  obtain ⟨e⟩ := NFMeta.mod_split _ _ _ hi hd hx
  exact NFMeta.assemble e f

theorem nonempty_addEquiv_pow_fixedBy_prod_fixedByQuotient_zLocalizationAway {G : Type v}
    [Group G] [Fintype G] {p q s g : ℕ} {σ τ : G} (hp : p.Prime) (hq1 : q ≠ 1)
    (hs : s * q = p - 1) (hg : IsPrimitiveRoot (g : ZMod p) (p - 1)) (hσ : orderOf σ = p)
    (hτ : orderOf τ = q) (hrel : τ * σ * τ⁻¹ = σ ^ (g ^ s))
    (hgen : Subgroup.closure ({σ, τ} : Set G) = ⊤)
    (A : Rep.{w} (Localization.Away ((p * q : ℕ) : ℤ)) G) :
    Nonempty ((Fin s → A.V) ≃+
      ((Fin s → Representation.fixedBy A.ρ σ) ×
        (Fin (p - 1) → Representation.fixedByQuotient A.ρ τ))) := by
  have h : IsUnit ((p : Localization.Away ((p*q : ℕ) : ℤ)) * (q : Localization.Away ((p*q : ℕ) : ℤ))) := by
    have haux (n : ℕ) : IsUnit (n : Localization.Away (n:ℤ)) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n:ℤ)) (n:ℤ))
    rw [← Nat.cast_mul]
    exact haux (p*q)
  obtain ⟨hp',hq'⟩ := IsUnit.mul_iff.mp h
  exact nonempty_addEquiv_pow_fixedBy_prod_fixedByQuotient A hp hq1 hs hg hσ hτ hrel hgen hp' hq'

theorem nonempty_addEquiv_quotientInvariants_pow_fixedByQuotient_zLocalizationAway {G : Type v}
    [Group G] [Fintype G] {p q s g : ℕ} {σ τ : G} (hp : p.Prime) (hq1 : q ≠ 1)
    (hs : s * q = p - 1) (hg : IsPrimitiveRoot (g : ZMod p) (p - 1)) (hσ : orderOf σ = p)
    (hτ : orderOf τ = q) (hrel : τ * σ * τ⁻¹ = σ ^ (g ^ s))
    (hgen : Subgroup.closure ({σ, τ} : Set G) = ⊤)
    (A : Rep.{w} (Localization.Away ((p * q : ℕ) : ℤ)) G) :
    Nonempty ((Fin s → A.V ⧸ A.ρ.invariants) ≃+
      ((Fin s → Representation.fixedByQuotient A.ρ σ) ×
        (Fin (p - 1) → Representation.fixedByQuotient A.ρ τ))) := by
  have h : IsUnit ((p : Localization.Away ((p*q : ℕ) : ℤ)) * (q : Localization.Away ((p*q : ℕ) : ℤ))) := by
    have haux (n : ℕ) : IsUnit (n : Localization.Away (n:ℤ)) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n:ℤ)) (n:ℤ))
    rw [← Nat.cast_mul]
    exact haux (p*q)
  obtain ⟨hp',hq'⟩ := IsUnit.mul_iff.mp h
  exact nonempty_addEquiv_quotientInvariants_pow_fixedByQuotient A hp hq1 hs hg hσ hτ hrel hgen hp' hq'

end Metacyclic
