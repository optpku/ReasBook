/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Definition_16_62
public import Mathlib.NumberTheory.NumberField.Norm

@[expose] public noncomputable section
universe u
open scoped WithZero NumberField
open IsDedekindDomain
namespace NumberField.NFResiduePower
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {ζ : K}

lemma index_dvd (hζ : IsPrimitiveRoot ζ n) (p : HeightOneSpectrum (𝓞 K))
    (hn : (n : 𝓞 K) ∉ p.asIdeal) : n ∣ p.asIdeal.absNorm - 1 := by
  have hn' : ¬ Ideal.span {(n : 𝓞 K)} ≤ p.asIdeal :=
    fun h => hn (h (Ideal.subset_span (Set.mem_singleton _)))
  letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field _
  have h := Subgroup.card_subgroup_dvd_card (rootsOfUnity n (𝓞 K ⧸ p.asIdeal))
  rw [natCard_rootsOfUnity_quot hζ _ p.isMaximal hn',Nat.card_units] at h
  exact h

/-- The global numerator need only be a unit modulo the prime. -/
lemma lift_unique (hζ : IsPrimitiveRoot ζ n) (p : HeightOneSpectrum (𝓞 K))
    (α : 𝓞 K) (hn : (n : 𝓞 K) ∉ p.asIdeal) (hα : α ∉ p.asIdeal) :
    ∃! s : rootsOfUnity n (𝓞 K), Ideal.Quotient.mk p.asIdeal ((s : (𝓞 K)ˣ) : 𝓞 K) =
      Ideal.Quotient.mk p.asIdeal α ^ ((p.asIdeal.absNorm - 1) / n) := by
  have hn' : ¬ Ideal.span {(n : 𝓞 K)} ≤ p.asIdeal :=
    fun h => hn (h (Ideal.subset_span (Set.mem_singleton _)))
  have hd := index_dvd hζ p hn
  let s := (rootsOfUnityEquivPrimitiveRoot hζ).symm
    (PowerResidueSymbolUnit hζ p.asIdeal p.isMaximal hn' hd α hα)
  have hs : Ideal.Quotient.mk p.asIdeal ((s : (𝓞 K)ˣ) : 𝓞 K) =
      Ideal.Quotient.mk p.asIdeal α ^ ((p.asIdeal.absNorm - 1) / n) :=
    PowerResidueSymbolUnit.modEq hζ _ p.isMaximal hn' hd α hα
  exact ⟨s,hs,fun t ht => rootsOfUnityMapQuot_injective hζ p.isMaximal hn'
    (Units.ext (ht.trans hs.symm))⟩

end NumberField.NFResiduePower
