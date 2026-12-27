/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_38_SPower
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

noncomputable section

universe u

open scoped NumberField

open IsDedekindDomain

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

theorem sUnitModNthPowers_mulEquiv (n : ℕ) (hn : 0 < n)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hζ : (primitiveRoots n K).Nonempty) :
    Nonempty (Set.unit S K ⧸ (powMonoidHom n : Set.unit S K →* Set.unit S K).range ≃*
      Multiplicative (Fin (S.ncard + Fintype.card (InfinitePlace K)) → ZMod n)) := by
  have h := NFSKummer.power_coordinates hn hζ hS.toFinset
  rw [Set.Finite.coe_toFinset] at h
  rw [Set.ncard_eq_toFinset_card S hS]
  exact h

theorem sUnitModNthPowers_card (n : ℕ) (hn : 0 < n)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hζ : (primitiveRoots n K).Nonempty) :
    Nat.card (Set.unit S K ⧸ (powMonoidHom n : Set.unit S K →* Set.unit S K).range) =
      n ^ (S.ncard + Fintype.card (InfinitePlace K)) := by
  obtain ⟨e⟩ := sUnitModNthPowers_mulEquiv n hn S hS hζ
  rw [Nat.card_congr e.toEquiv,Nat.card_congr Multiplicative.toAdd,Nat.card_fun,
    Nat.card_zmod,Nat.card_fin]

theorem sUnit_inf_pow_range_eq (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 K))) :
    Set.unit S K ⊓ (powMonoidHom n : Kˣ →* Kˣ).range =
      (((powMonoidHom n : Set.unit S K →* Set.unit S K).range).map
        (Set.unit S K).subtype) := by
  ext x
  constructor
  · rintro ⟨hx,⟨a,rfl⟩⟩
    by_cases hn : n = 0
    · subst n
      exact ⟨_,⟨1,rfl⟩,by simp⟩
    have ha : a ∈ Set.unit S K := by
      intro p hp
      have h : p.valuation K ((a ^ n : Kˣ) : K) = 1 := hx p hp
      rw [Units.val_pow_eq_pow_val,map_pow] at h
      exact (pow_eq_one_iff_of_nonneg zero_le hn).mp h
    exact ⟨_,⟨⟨a,ha⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨(Set.unit S K).pow_mem a.property n,⟨a.val,rfl⟩⟩

end NumberField
