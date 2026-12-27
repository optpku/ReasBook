/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_19_KummerPower
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Theorem 15.14 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

universe u v

/-- Kummer duality, with characters taking values in the `n`-th roots of unity.
The formula determines the character for each choice of an `n`-th root of
the representative. -/
theorem exists_kummerDuality {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {n : ℕ} (hn : n ≠ 0) (hζ : (primitiveRoots n K).Nonempty)
    (hpow : ∀ σ : L ≃ₐ[K] L, σ ^ n = 1) :
    let A := kummerPowSubgroup (K := K) L n
    let P : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range
    ∃ e : (A ⧸ P.subgroupOf A) ≃* ((L ≃ₐ[K] L) →* rootsOfUnity n L),
      ∀ (a : A) (b : Lˣ),
        b ^ n = Units.map (algebraMap K L).toMonoidHom a.val →
          ∀ σ : L ≃ₐ[K] L,
            ((e (QuotientGroup.mk a) σ : Lˣ) : L) = σ (b : L) / (b : L) := by
  exact kummer_duality hn hζ hpow

end NumberField
