/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_116
public import NumberFields_Keune_2023.Ch13.Proposition_13_115_Artin
public import NumberFields_Keune_2023.Ch13.Proposition_13_115_RayClass

/-! # Corollary 13.52 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

namespace NumberField.Modulus

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The Artin map identifies the quotient by the relative norm subgroup
times the ray with the abelian Galois group. -/
theorem nonempty_relativeRayClassGroup_mulEquiv_gal (m : Modulus K)
    (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L))
    (hφ : m.IsArtinMapFor L φ) :
    ∃ e : (m.RelativeRayClassGroup L) ≃* (L ≃ₐ[K] L),
      ∀ a : m.coprimeSubgroup, e (RelativeRayClassGroup.mk m L a) = φ a.val := by
  let f := φ.comp m.coprimeSubgroup.subtype
  have hk : f.ker = m.relativeRaySubgroup L :=
    ker_artinOnCoprime_eq_relativeRaySubgroup m L φ hφ
  let e := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f (surj_coprime_of_artin m φ hφ))
  exact ⟨e,fun _ => rfl⟩

end NumberField.Modulus
