/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_66_GaloisAction
public import NumberFields_Keune_2023.Ch20.Definition_20_2
public import NumberFields_Keune_2023.Ch20.Remark_20_61_SAdeleRing

@[expose] public section

open scoped NumberField
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace GaloisAdeleExtension

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The `G`-fixed `S`-adèles of `L`: the subring `𝔸^S(L)^G = 𝔸(L)^G ⊓ 𝔸^S(L)` of `𝔸(L)`,
intersecting the fixed-point subring of the carried Galois action with the relative `S`-adèle
subring `𝔸^S(L)`. -/
def fixedSAdeleSubring (E : GaloisAdeleExtension K L)
    (S : Set (HeightOneSpectrum (𝓞 K))) : Subring (AdeleRing (𝓞 L) L) :=
  E.fixedAdeleSubring ⊓ SAdeleRing K L S

/-- The image of the absolute `S`-adèles `𝔸^S(K)` of `K` under the relative adèle embedding:
the subring `𝔸^S(K) ⊆ 𝔸(L)` obtained by transporting the integrality conditions along
`adelRingHom`. -/
def SAdeleRingBaseImage (E : GaloisAdeleExtension K L)
    (S : Set (HeightOneSpectrum (𝓞 K))) : Subring (AdeleRing (𝓞 L) L) :=
  (SAdeleRingBase K S).map E.adelRingHom

theorem fixedSAdeleSubring_eq (E : GaloisAdeleExtension K L)
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    E.fixedSAdeleSubring S = E.SAdeleRingBaseImage S := by
  have hi (a : AdeleRing (𝓞 K) K) :
      E.adelRingHom a ∈ SAdeleRing K L S ↔ a ∈ SAdeleRingBase K S := by
    rw [E.embedding_eq,mem_SAdeleRing_iff,mem_SAdeleRingBase_iff]
    constructor
    · intro h p hp
      obtain ⟨q,hq⟩ := AdeleDescent.surj_under K L p
      have hl : q.asIdeal.LiesOver p.asIdeal := by
        rw [← hq]
        exact AdeleDescent.over_fin K q
      exact (AdeleDescent.embed_integral a p q hl).mp (h p hp q hl)
    · intro h p hp q hq
      exact (AdeleDescent.embed_integral a p q hq).mpr (h p hp)
  ext x
  constructor
  · rintro ⟨hx,hS⟩
    obtain ⟨a,rfl⟩ := (E.embed_range_eq_fixed x).mp hx
    exact ⟨a,(hi a).mp hS,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨E.adelRingHom_mem_fixedAdeleSubring a,(hi a).mpr ha⟩

theorem mem_fixedSAdeleSubring_iff (E : GaloisAdeleExtension K L)
    (S : Set (HeightOneSpectrum (𝓞 K))) {x : AdeleRing (𝓞 L) L} :
    x ∈ E.fixedSAdeleSubring S ↔ x ∈ E.SAdeleRingBaseImage S := by
  rw [fixedSAdeleSubring_eq]

end GaloisAdeleExtension

end NumberField
