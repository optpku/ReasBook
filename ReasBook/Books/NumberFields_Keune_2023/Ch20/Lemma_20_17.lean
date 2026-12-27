/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Lemma_20_17_SIdele
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

open scoped NumberField

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

theorem sIdeleSubgroup_isOpen (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsOpen (SIdeleSubgroup K S : Set (IdeleGroup K)) :=
  by
    let S' : Set (FiniteAdeleRing (𝓞 K) K) :=
      {y | ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → y v ∈ v.adicCompletionIntegers K}
    have ho : IsOpen S' := RestrictedProduct.isOpen_forall_imp_mem
      (A:=fun v : HeightOneSpectrum (𝓞 K) => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (p:=fun v => v ∉ S) (fun _ => Valued.isOpen_valuationSubring _)
    have hc : Continuous (fun a : IdeleGroup K => (a : AdeleRing (𝓞 K) K).2) :=
      continuous_snd.comp Units.continuous_val
    have hi : Continuous (fun a : IdeleGroup K => ((a⁻¹ : IdeleGroup K) : AdeleRing (𝓞 K) K).2) :=
      continuous_snd.comp Units.continuous_coe_inv
    exact (ho.preimage hc).inter (ho.preimage hi)

def sIdeleOpenSubgroup (S : Set (HeightOneSpectrum (𝓞 K))) : OpenSubgroup (IdeleGroup K) :=
  ⟨SIdeleSubgroup K S, sIdeleSubgroup_isOpen K S⟩

/-- The subgroup underlying the bundled open subgroup `sIdeleOpenSubgroup K S` is the `S`-idèle
subgroup `NumberField.SIdeleSubgroup K S`. -/
theorem sIdeleOpenSubgroup_toSubgroup (S : Set (HeightOneSpectrum (𝓞 K))) :
    (sIdeleOpenSubgroup K S : Subgroup (IdeleGroup K)) = SIdeleSubgroup K S :=
  rfl

/-- Membership in the bundled open subgroup `sIdeleOpenSubgroup K S` is membership in the
`S`-idèle subgroup `NumberField.SIdeleSubgroup K S`. -/
@[simp]
theorem sIdeleOpenSubgroup_mem_iff (S : Set (HeightOneSpectrum (𝓞 K))) {x : IdeleGroup K} :
    x ∈ (sIdeleOpenSubgroup K S : Subgroup (IdeleGroup K)) ↔ x ∈ SIdeleSubgroup K S :=
  Iff.rfl

/-- Membership in the bundled open subgroup `sIdeleOpenSubgroup K S` agrees with membership in the
`S`-idèle subgroup `NumberField.SIdeleSubgroup K S`, hence with the integrality condition at the
finite primes `𝔭 ∉ S` of `mem_SIdeleSubgroup_iff`. -/
@[simp]
theorem mem_sIdeleOpenSubgroup (S : Set (HeightOneSpectrum (𝓞 K))) {x : IdeleGroup K} :
    x ∈ sIdeleOpenSubgroup K S ↔ x ∈ SIdeleSubgroup K S :=
  Iff.rfl

/-- The carrier of the bundled open subgroup `sIdeleOpenSubgroup K S` is the `S`-idèle subgroup
`NumberField.SIdeleSubgroup K S`, so the bundled and unbundled presentations agree on the
underlying set of `𝕁(K)`. -/
@[simp]
theorem sIdeleOpenSubgroup_coe (S : Set (HeightOneSpectrum (𝓞 K))) :
    (sIdeleOpenSubgroup K S : Set (IdeleGroup K)) =
      (SIdeleSubgroup K S : Set (IdeleGroup K)) :=
  rfl

end NumberField
