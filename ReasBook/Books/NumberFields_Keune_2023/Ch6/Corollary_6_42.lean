/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch6.Corollary_6_42_Factorization
public import NumberFields_Keune_2023.Ch6.Proposition_6_41
public import NumberFields_Keune_2023.Ch6.Exercise_6_67_Localization
public import Mathlib.RingTheory.Ideal.Maps

/-! # Corollary 6.26 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

namespace IsDedekindDomain

open Function

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

theorem comap_map_localizationAt_eq_maxPowDividingProd (P : Set (HeightOneSpectrum R))
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ 0) :
    (Ideal.map (algebraMap R (localizationAt P K)) 𝔞).comap (algebraMap R (localizationAt P K)) =
      maxPowDividingProd P 𝔞 := by
  classical
  let f (p : HeightOneSpectrum R) := p.maxPowDividing 𝔞
  have hf : (P ∩ Function.mulSupport f).Finite :=
    (Ideal.hasFiniteMulSupport h𝔞).subset Set.inter_subset_right
  have hcoprime : (hf.toFinset : Set (HeightOneSpectrum R)).Pairwise
      (IsCoprime on f) := by
    intro p hp q hq hpq
    rw [Function.onFun]
    dsimp [f, HeightOneSpectrum.maxPowDividing]
    exact HeightOneSpectrum.isCoprime_pow_of_ne _ _ hpq _ _
  unfold maxPowDividingProd
  rw [finprod_mem_eq_prod f hf, Ideal.prod_eq_iInf_of_pairwise_isCoprime hcoprime]
  ext x
  rw [Ideal.mem_comap, mem_map_localizationAt_iff P K 𝔞 h𝔞]
  have hequiv (p : HeightOneSpectrum R) :
      p.valuation K ((algebraMap R (localizationAt P K) x : localizationAt P K) : K)
        ≤ p.idealValuation 𝔞 ↔ x ∈ f p := by
    change p.valuation K (algebraMap R K x) ≤ p.idealValuation 𝔞 ↔ x ∈ p.maxPowDividing 𝔞
    rw [p.valuation_of_algebraMap, HeightOneSpectrum.idealValuation,
      HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity h𝔞 _]
  simp only [hequiv, Submodule.mem_iInf, Set.Finite.mem_toFinset, Set.mem_inter_iff,
    Function.mem_mulSupport]
  constructor
  · exact fun h p hp => h p hp.1
  · intro h p hp
    by_cases hn : f p = 1
    · simp [hn]
    · exact h p ⟨hp, hn⟩

end IsDedekindDomain

end
