/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
public import NumberFields_Keune_2023.Ch15.Proposition_15_74_LocalArtinMap
public import NumberFields_Keune_2023.Ch20.Notation_20_57_CompletionProduct

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

noncomputable def localNormSubgroup (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)] :
    Subgroup ((𝔭.adicCompletion K)ˣ) :=
  (Units.map (Algebra.norm (𝔭.adicCompletion K) :
    ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L) →* (𝔭.adicCompletion K))).range

theorem mem_localNormSubgroup_iff (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (y : (𝔭.adicCompletion K)ˣ) :
    y ∈ localNormSubgroup (L := L) 𝔭 𝔮 ↔
      ∃ x : ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)ˣ,
        Units.map (Algebra.norm (𝔭.adicCompletion K) :
          ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L) →* (𝔭.adicCompletion K)) x = y := by
  rfl

theorem one_mem_localNormSubgroup (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)] :
    (1 : (𝔭.adicCompletion K)ˣ) ∈ localNormSubgroup (L := L) 𝔭 𝔮 := by
  exact (localNormSubgroup (L := L) 𝔭 𝔮).one_mem

theorem pow_mem_localNormSubgroup (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    [FiniteDimensional (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : (𝔭.adicCompletion K)ˣ) :
    a ^ Module.finrank (𝔭.adicCompletion K)
        ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L) ∈
      localNormSubgroup (L := L) 𝔭 𝔮 := by
  let F := 𝔭.adicCompletion K
  let E := (𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L
  change ∃ x : Eˣ, Units.map (Algebra.norm F : E →* F) x = a ^ Module.finrank F E
  refine ⟨Units.map (algebraMap F E).toMonoidHom a, ?_⟩
  apply Units.ext
  change Algebra.norm F (algebraMap F E (a : F)) = (a : F) ^ Module.finrank F E
  rw [Algebra.norm_algebraMap]

theorem localNormSubgroup_le_pow (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    [FiniteDimensional (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)] :
    (powMonoidHom (Module.finrank (𝔭.adicCompletion K)
        ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)) :
        ((𝔭.adicCompletion K)ˣ) →* ((𝔭.adicCompletion K)ˣ)).range ≤
      localNormSubgroup (L := L) 𝔭 𝔮 := by
  rintro _ ⟨a,rfl⟩
  exact pow_mem_localNormSubgroup 𝔭 𝔮 a

end NumberField
