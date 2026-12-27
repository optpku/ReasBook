/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K]

namespace Modulus

def dvd (𝔪 𝔫 : Modulus K) : Prop :=
  𝔪.finitePart ∣ 𝔫.finitePart ∧ 𝔪.infinitePart ⊆ 𝔫.infinitePart

/-- The divisibility relation `∣` on moduli of `K`, so that `𝔪 ∣ 𝔫` is `Modulus.dvd 𝔪 𝔫`. -/
instance instDvd : Dvd (Modulus K) where
  dvd := dvd

/-- Rewriting form of the divisibility relation on moduli of `K`: `𝔪 ∣ 𝔫` holds exactly when
`𝔪₀ ∣ 𝔫₀` and `𝔪_∞ ⊆ 𝔫_∞`. -/
theorem dvd_def (𝔪 𝔫 : Modulus K) :
    𝔪 ∣ 𝔫 ↔ 𝔪.finitePart ∣ 𝔫.finitePart ∧ 𝔪.infinitePart ⊆ 𝔫.infinitePart := Iff.rfl

/-- Every modulus of `K` divides itself. -/
theorem dvd_refl (𝔪 : Modulus K) : 𝔪 ∣ 𝔪 := ⟨_root_.dvd_refl _, Set.Subset.rfl⟩

/-- Divisibility of moduli of `K` is transitive. -/
theorem dvd_trans {𝔪 𝔫 𝔩 : Modulus K} (h₁ : 𝔪 ∣ 𝔫) (h₂ : 𝔫 ∣ 𝔩) : 𝔪 ∣ 𝔩 := ⟨_root_.dvd_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩

section NumberField

variable [NumberField K]

theorem coprimeSubgroup_le {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) :
    𝔫.coprimeSubgroup ≤ 𝔪.coprimeSubgroup := by
  intro I hI p hp
  apply hI p
  refine lt_of_lt_of_le hp ?_
  let P := Associates.mk p.asIdeal
  have hP : Irreducible P := Associates.irreducible_mk.mpr p.irreducible
  have hm : Associates.mk 𝔪.finitePart ≠ 0 :=
    Associates.mk_ne_zero.mpr 𝔪.finitePart_ne_bot
  have hn : Associates.mk 𝔫.finitePart ≠ 0 :=
    Associates.mk_ne_zero.mpr 𝔫.finitePart_ne_bot
  have hmn : Associates.mk 𝔪.finitePart ≤ Associates.mk 𝔫.finitePart :=
    Associates.mk_le_mk_iff_dvd.mpr h.1
  have hpow : P ^ 𝔪.finiteExponent p ≤ Associates.mk 𝔪.finitePart :=
    (Associates.prime_pow_dvd_iff_le hm hP).mpr le_rfl
  exact (Associates.prime_pow_dvd_iff_le hn hP).mp (hpow.trans hmn)

abbrev DirichletChar (K : Type u) [Field K] [NumberField K] (𝔪 : Modulus K) : Type u :=
  𝔪.RayClassGroup →* ℂˣ

/-- A Dirichlet character modulo `𝔪` is determined by its values on the classes
`RayClassGroup.mk 𝔪 I` of fractional ideals `I` relatively prime to `𝔪₀`. -/
theorem DirichletChar.ext {𝔪 : Modulus K} {χ ψ : DirichletChar K 𝔪}
    (h : ∀ I : 𝔪.coprimeSubgroup, χ (RayClassGroup.mk 𝔪 I) = ψ (RayClassGroup.mk 𝔪 I)) :
    χ = ψ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨I,rfl⟩ := QuotientGroup.mk'_surjective (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup) x
  exact h I

theorem DirichletChar.mul_apply {𝔪 : Modulus K} (χ ψ : DirichletChar K 𝔪)
    (a : 𝔪.RayClassGroup) : (χ * ψ) a = χ a * ψ a := rfl

end NumberField

end Modulus

end NumberField
