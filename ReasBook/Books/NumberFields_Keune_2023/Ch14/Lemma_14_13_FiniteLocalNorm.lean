/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Lemma_14_13_Congruence
public import NumberFields_Keune_2023.Ch14.Lemma_14_13_Approximation
public import NumberFields_Keune_2023.Ch14.Lemma_14_12
public import NumberFields_Keune_2023.Ch14.Proposition_14_28_IndexGroup
public import NumberFields_Keune_2023.Ch14.Exercise_14_40_LocalNorm
public import NumberFields_Keune_2023.Ch14.Lemma_14_14
public import NumberFields_Keune_2023.Ch14.Lemma_14_14_InfiniteLocalNorm
public import NumberFields_Keune_2023.Ch14.Assumption_14_16
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import NumberFields_Keune_2023.Ch11.Lemma_11_41_PrincipalUnits
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

open scoped NumberField

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮 : HeightOneSpectrum (𝓞 L))
  [𝔮.asIdeal.LiesOver 𝔭.asIdeal] [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
  [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
  [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)]

def finiteLocalNormSubgroup (t : ℕ) : Subgroup (𝔭.adicCompletion K)ˣ :=
  Algebra.normGroup (𝔭.adicCompletion K) (𝔮.adicCompletion L) ⊔
    (𝔭.adicCompletionIntegers K).higherPrincipalUnitGroup t

/-- Membership in the local group `N_𝔭^𝔮(L_𝔮ˣ)·(1 + 𝔭̂ ^ t)`: a unit `x` of the completion
`K_𝔭` lies in it exactly when it is a local norm times a level-`t` higher principal unit. -/
theorem mem_finiteLocalNormSubgroup_iff {t : ℕ} {x : (𝔭.adicCompletion K)ˣ} :
    x ∈ finiteLocalNormSubgroup 𝔭 𝔮 t ↔
      ∃ a ∈ Algebra.normGroup (𝔭.adicCompletion K) (𝔮.adicCompletion L),
        ∃ b ∈ (𝔭.adicCompletionIntegers K).higherPrincipalUnitGroup t, a * b = x :=
  Subgroup.mem_sup

abbrev finiteLocalNormQuotient (t : ℕ) : Type u :=
  (𝔭.adicCompletion K)ˣ ⧸ finiteLocalNormSubgroup 𝔭 𝔮 t

-- Lemma 14.3 uses the finite cyclic setting of §14.1 and every positive t.
variable [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
theorem normUnitsOneModSubgroup_le_comap_finiteLocalNormSubgroup (t : ℕ)
    (hpow : 𝔭.asIdeal ^ t ≠ ⊥) (ht : 1 ≤ t) :
    normUnitsOneModSubgroup (ofIdeal (𝔭.asIdeal ^ t) hpow) L ≤
      (finiteLocalNormSubgroup 𝔭 𝔮 t).comap
        (Units.map (algebraMap K (𝔭.adicCompletion K))) := by
  letI := NFLocalRay.local_finite 𝔭 𝔮
  refine sup_le ?_ ?_
  · rintro _ ⟨a,rfl⟩
    have he := exists_global_element_with_local_norm 𝔭 𝔮 a.val
    obtain ⟨b,hb⟩ := he
    let y : (𝔭.adicCompletion K)ˣ := Units.map (algebraMap K (𝔭.adicCompletion K))
      (Units.map (Algebra.norm K : L →* K) a)
    have hbn : algebraMap L (𝔮.adicCompletion L) b ≠ 0 := by
      intro h
      apply y.ne_zero
      change algebraMap K (𝔭.adicCompletion K) (Algebra.norm K a.val) = 0
      rw [← hb,h,Algebra.norm_zero]
    apply (show Algebra.normGroup (𝔭.adicCompletion K) (𝔮.adicCompletion L) ≤
      finiteLocalNormSubgroup 𝔭 𝔮 t from le_sup_left)
    exact ⟨Units.mk0 _ hbn,Units.ext hb⟩
  · intro x hx
    exact (show (𝔭.adicCompletionIntegers K).higherPrincipalUnitGroup t ≤
      finiteLocalNormSubgroup 𝔭 𝔮 t from le_sup_right) ((NFLocalRay.global_iff 𝔭 t hpow ht x).mp hx)

def finiteLocalNormQuotientMap (t : ℕ) (hpow : 𝔭.asIdeal ^ t ≠ ⊥)
    (ht : 1 ≤ t) :
    artinUnitQuotient (ofIdeal (𝔭.asIdeal ^ t) hpow) L →* finiteLocalNormQuotient 𝔭 𝔮 t :=
  QuotientGroup.map (normUnitsOneModSubgroup (ofIdeal (𝔭.asIdeal ^ t) hpow) L)
    (finiteLocalNormSubgroup 𝔭 𝔮 t) (Units.map (algebraMap K (𝔭.adicCompletion K)))
    (normUnitsOneModSubgroup_le_comap_finiteLocalNormSubgroup 𝔭 𝔮 t hpow ht)

/-- The induced map on representatives: the class of a unit `α` of `K` is sent to the class of its
image `algebraMap K (𝔭.adicCompletion K) α` in `K_𝔭ˣ`. This is the statement that
`finiteLocalNormQuotientMap` is induced by the inclusion `Kˣ → K_𝔭ˣ`. -/
theorem finiteLocalNormQuotientMap_mk (t : ℕ) (hpow : 𝔭.asIdeal ^ t ≠ ⊥)
    (ht : 1 ≤ t) (α : Kˣ) :
    finiteLocalNormQuotientMap 𝔭 𝔮 t hpow ht
        (QuotientGroup.mk α :
          artinUnitQuotient (ofIdeal (𝔭.asIdeal ^ t) hpow) L) =
      (QuotientGroup.mk (Units.map (algebraMap K (𝔭.adicCompletion K)) α) :
        finiteLocalNormQuotient 𝔭 𝔮 t) := rfl

end Modulus

end NumberField
