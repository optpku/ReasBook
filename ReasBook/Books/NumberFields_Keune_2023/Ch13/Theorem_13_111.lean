/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_111_Count
public import NumberFields_Keune_2023.Ch13.Theorem_13_111_Fixed
public import NumberFields_Keune_2023.Ch13.Notation_13_110

/-! # Theorem 13.48 · Keune, *Number Fields* -/

@[expose] public section

universe u

open scoped NumberField IsMulCommutative
open IsDedekindDomain
namespace NumberField.ArtinAtModulus

set_option maxHeartbeats 1200000 in
theorem restrictedArtinMap_surjective
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (Φ : GeneralizedArtinMap K L) (m : Modulus K) (hm : ContainsRamifiedPrimes m L) :
    Function.Surjective (restrictedArtinMap Φ m hm) := by
  let H := (restrictedArtinMap Φ m hm).range
  let E := IntermediateField.fixedField H
  let B := {p : Ideal (𝓞 K) | p.IsMaximal ∧ p ∣ m.finitePart}
  have hb : B.Finite := by
    apply ((Ideal.finite_factors m.finitePart_ne_bot).image HeightOneSpectrum.asIdeal).subset
    intro p h
    letI := h.1
    exact ⟨⟨p,h.1.isPrime,NeZero.ne p⟩, h.2, rfl⟩
  have he : ∀ x : E, ∀ σ ∈ H, σ (x : L) = x :=
    fun x => (IntermediateField.mem_fixedField_iff H _).mp x.property
  have hE : Module.finrank K E ≤ 1 := by
    apply NFImage.upper B hb (fun _ h => h.1)
    intro p hp hn q hq hl
    let v : HeightOneSpectrum (𝓞 K) := ⟨p,hp.isPrime,NeZero.ne p⟩
    letI : q.IsPrime := hq
    letI : q.LiesOver v.asIdeal := hl
    exact NFImage.split_fixed Φ m hm E he v (fun h => hn ⟨hp,h⟩) q
  have h1 := le_antisymm hE (show 1 ≤ Module.finrank K E from Module.finrank_pos)
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  change Nat.card H = _
  rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank K E L, h1, one_mul]
  exact (IntermediateField.finrank_fixedField_eq_card H).symm

end NumberField.ArtinAtModulus
