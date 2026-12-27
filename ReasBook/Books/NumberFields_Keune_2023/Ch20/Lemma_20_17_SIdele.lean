/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Definition_20_2
public import NumberFields_Keune_2023.Ch20.Proposition_20_19_Idele

@[expose] public section

open scoped NumberField

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

def SIdeleSubgroup (S : Set (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup K) where
  carrier := {x | (x : AdeleRing (𝓞 K) K) ∈ SAdeleRingBase K S ∧
    (x⁻¹ : IdeleGroup K).val ∈ SAdeleRingBase K S}
  one_mem' := ⟨(SAdeleRingBase K S).one_mem,(SAdeleRingBase K S).one_mem⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨(SAdeleRingBase K S).mul_mem hx.1 hy.1,by
      rw [mul_inv_rev]
      exact (SAdeleRingBase K S).mul_mem hy.2 hx.2⟩
  inv_mem' := by
    intro x hx
    exact ⟨hx.2,by rw [inv_inv];exact hx.1⟩

/-- Membership in the `S`-idèle subgroup `𝕁^S(K)`: an idèle of `K` is an `S`-idèle exactly when
its component and its inverse are integral at every finite prime `𝔭 ∉ S`. The infinite places are unrestricted. -/
lemma mem_SIdeleSubgroup_iff {S : Set (HeightOneSpectrum (𝓞 K))} {x : IdeleGroup K} :
    x ∈ SIdeleSubgroup K S ↔
      ∀ q ∉ S, x.val.2 q ∈ q.adicCompletionIntegers K ∧
        (x⁻¹ : IdeleGroup K).val.2 q ∈ q.adicCompletionIntegers K :=
  ⟨fun h q hq => ⟨h.1 q hq,h.2 q hq⟩,
    fun h => ⟨fun q hq => (h q hq).1,fun q hq => (h q hq).2⟩⟩

lemma SIdeleSubgroup_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    SIdeleSubgroup K S ≤ SIdeleSubgroup K T :=
  fun _ hx => ⟨SAdeleRingBase_mono K h hx.1,SAdeleRingBase_mono K h hx.2⟩

lemma mem_SIdeleSubgroup_empty_iff {x : IdeleGroup K} :
    x ∈ SIdeleSubgroup K (∅ : Set (HeightOneSpectrum (𝓞 K))) ↔
      ∀ q, x.val.2 q ∈ q.adicCompletionIntegers K ∧
        (x⁻¹ : IdeleGroup K).val.2 q ∈ q.adicCompletionIntegers K :=
  by simp [mem_SIdeleSubgroup_iff]

end NumberField
