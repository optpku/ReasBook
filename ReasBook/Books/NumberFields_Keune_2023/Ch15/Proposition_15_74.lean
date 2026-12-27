/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_74_LocalArtinMap

/-! # Proposition 15.44 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L] {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem LocalArtinMap.apply_eq_frobenius_zpow (A : LocalArtinMap K L 𝔭)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) (a : (𝔭.adicCompletion K)ˣ) :
    A.toFun a = A.frobenius ^ (𝔭.adicValuation K (a : 𝔭.adicCompletion K)) := by
  obtain ⟨c,hc,happrox⟩ := A.exists_approx a
  have hratio : Valued.v ((c : 𝔭.adicCompletion K) / (a : 𝔭.adicCompletion K)) = 1 := by
    simpa only [map_one] using (Valuation.map_eq_of_sub_lt Valued.v (x := (1 : 𝔭.adicCompletion K)) (by simpa using happrox))
  rw [Valuation.map_div] at hratio
  have hv : Valued.v (c : 𝔭.adicCompletion K) = Valued.v (a : 𝔭.adicCompletion K) :=
    (div_eq_one_iff_eq ((Valuation.ne_zero_iff (Valued.v : Valuation (𝔭.adicCompletion K) ℤᵐ⁰)).mpr (Units.ne_zero a))).mp hratio
  have hv' : 𝔭.adicValuation K (c : 𝔭.adicCompletion K) = 𝔭.adicValuation K (a : 𝔭.adicCompletion K) := by
    simp only [HeightOneSpectrum.adicValuation,hv]
  rw [A.toFun_spec a c hc happrox, HeightOneSpectrum.normalizedPrincipalIdeal_spec, map_mul,hc,one_mul,map_zpow,hv']
  simp [LocalArtinMap.frobenius]

theorem LocalArtinMap.toFun_eq_one_of_adicValuation_eq_zero (A : LocalArtinMap K L 𝔭)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) (a : (𝔭.adicCompletion K)ˣ)
    (ha : 𝔭.adicValuation K (a : 𝔭.adicCompletion K) = 0) : A.toFun a = 1 := by
  rw [A.apply_eq_frobenius_zpow hunr a,ha,zpow_zero]

end NumberField
