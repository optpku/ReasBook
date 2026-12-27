/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Counts
public import NumberFields_Keune_2023.Ch7.Proposition_7_140
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public noncomputable section
open scoped Pointwise nonZeroDivisors NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
universe u
namespace FractionalIdeal.NFSup
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

set_option maxHeartbeats 1300000 in
open Associates UniqueFactorizationMonoid in
lemma prime_count (q : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 K)) :
    count L q (v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) : Ideal (𝓞 L)) =
      (q.asIdeal.ramificationIdx (𝓞 K) : ℤ) * count K (under (𝓞 K) q) v.asIdeal := by
  classical
  have hv : v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot v.ne_bot
  rw [count_coe L q hv, factors_mk _ hv, count_some (irreducible_mk.mpr q.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective,map_subtype_coe_factors',
    factors_eq_normalizedFactors, Multiset.count_map_eq_count' _ _ (mk_injective (M := Ideal (𝓞 L))) q.asIdeal,
    count_maximal]
  split_ifs with h
  · haveI : q.asIdeal.LiesOver v.asIdeal := ⟨congrArg asIdeal h⟩
    rw [mul_one,Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count v.asIdeal q.asIdeal hv]
  · rw [mul_zero,Multiset.count_eq_zero.mpr, Nat.cast_zero]
    intro he
    have hl : v.asIdeal ≤ q.asIdeal.under (𝓞 K) :=
      Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors he))
    exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le (under (𝓞 K) q).isPrime.ne_top hl))

set_option maxHeartbeats 1300000 in
lemma extension_count (q : HeightOneSpectrum (𝓞 L)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    count L q (extendedHom L (𝓞 L) I.val) =
      (q.asIdeal.ramificationIdx (𝓞 K) : ℤ) * count K (under (𝓞 K) q) I.val := by
  let f := Units.map (extendedHom L (𝓞 L) (A := 𝓞 K) (K := K)).toMonoidHom
  refine prime_ind I (fun J => count L q (f J).val =
      (q.asIdeal.ramificationIdx (𝓞 K) : ℤ) * count K (under (𝓞 K) q) J.val) ?_ ?_ ?_
  · simp [count_one]
  · intro a b ha hb
    rw [map_mul,Units.val_mul,count_mul _ _ (f a).ne_zero (f b).ne_zero,
      Units.val_mul,count_mul _ _ a.ne_zero b.ne_zero,ha,hb,mul_add]
  · intro v n
    rw [map_zpow,Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,count_zpow,count_zpow]
    change _ * count L q (extendedHom L (𝓞 L) (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) = _
    rw [extendedHom_coeIdeal_eq_map,prime_count,coe_primeIdealUnit_count,mul_left_comm]

end FractionalIdeal.NFSup
