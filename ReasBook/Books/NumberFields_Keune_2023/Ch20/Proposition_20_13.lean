/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Definition_20_2
public import NumberFields_Keune_2023.Ch17.InversePrimePowerApproximation
public import Mathlib.NumberTheory.NumberField.AdeleRing

/-! # Proposition 20.7 · Keune, *Number Fields* -/

@[expose] public section

open scoped Pointwise WithZero NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace AdeleRing

variable (K : Type u) [Field K] [NumberField K]

/-- An element of a completion can be represented modulo its integers by
a principal element whose poles, if any, are confined to the specified prime. -/
private theorem exists_principal_part (q : HeightOneSpectrum (𝓞 K)) (x : q.adicCompletion K) :
    ∃ z : K, x - algebraMap K (q.adicCompletion K) z ∈ q.adicCompletionIntegers K ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ≠ q →
        algebraMap K (r.adicCompletion K) z ∈ r.adicCompletionIntegers K := by
  classical
  let E := q.adicCompletion K
  let O := q.adicCompletionIntegers K
  let V : Valuation E ℤᵐ⁰ := Valued.v
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp, fun r _ => by simp⟩
  have hV : V x ≠ 0 := (map_ne_zero V).mpr hx
  obtain ⟨n,hn⟩ := WithZero.exists_exp_neg_natCast_lt (inv_ne_zero hV)
  let m := IsLocalRing.maximalIdeal O
  have hm : m ≠ 0 := Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal O)
    (IsDiscreteValuationRing.not_isField O)
  have hxin : x ∈ ((m^n : Ideal O) : FractionalIdeal O⁰ E)⁻¹ := by
    apply (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero n hm))).mpr
    intro b hb
    obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hb
    apply (FractionalIdeal.mem_one_iff _).mpr
    have hle := (Ramification.mem_completionMaximalIdeal_pow_iff q n y).mp hy
    have h : V (x * (y : E)) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_right (hle.trans hn.le) (V x)).trans_eq (mul_inv_cancel₀ hV)
    exact ⟨⟨x * (y : E),h⟩,rfl⟩
  obtain ⟨z,hz,hxz⟩ := Ramification.exists_inversePrimePower_sub_mem_integers q n hxin
  refine ⟨z,hxz, ?_⟩
  intro r hr
  have hnle : ¬q.asIdeal ≤ r.asIdeal := by
    intro h
    exact hr (HeightOneSpectrum.ext ((q.isMaximal.eq_of_le r.isPrime.ne_top h).symm))
  obtain ⟨a,ha,har⟩ := Set.not_subset.mp hnle
  have hzn := (FractionalIdeal.mem_inv_iff
    (FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero n q.ne_bot))).mp hz
    (algebraMap (𝓞 K) K (a^n)) (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.pow_mem_pow ha n))
  obtain ⟨b,hb⟩ := (FractionalIdeal.mem_one_iff _).mp hzn
  change Valued.v (algebraMap K (r.adicCompletion K) z) ≤ (1 : ℤᵐ⁰)
  rw [show Valued.v (algebraMap K (r.adicCompletion K) z) = r.valuation K z from r.valuedAdicCompletion_eq_valuation' _]
  have h := congrArg (r.valuation K) hb
  rw [map_mul, r.valuation_of_algebraMap, r.valuation_of_algebraMap, map_pow,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr har, one_pow, mul_one] at h
  exact h ▸ r.intValuation_le_one b

theorem principalSubgroup_sup_SAdeleRingBase_empty :
    principalSubgroup (𝓞 K) K ⊔ (SAdeleRingBase K ∅).toAddSubgroup = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro x _
  have hbad : {v : HeightOneSpectrum (𝓞 K) | x.2 v ∉ v.adicCompletionIntegers K}.Finite := x.2.2
  let T := hbad.toFinset
  choose z hclose hoff using fun q => exists_principal_part K q (x.2 q)
  let k := ∑ q ∈ T, z q
  let y := x - algebraMap K (AdeleRing (𝓞 K) K) k
  apply AddSubgroup.mem_sup.mpr
  refine ⟨algebraMap K _ k, ⟨k,rfl⟩,y,?_, by dsimp [y]; abel⟩
  intro r _
  let O := r.adicCompletionIntegers K
  let f := algebraMap K (r.adicCompletion K)
  change x.2 r - f k ∈ O
  by_cases hr : r ∈ T
  · have hk : k = z r + ∑ q ∈ T.erase r, z q := (Finset.add_sum_erase T z hr).symm
    rw [hk,map_add,map_sum,sub_add_eq_sub_sub]
    exact O.sub_mem (hclose r) (O.sum_mem (fun q hq => hoff q r (Finset.ne_of_mem_erase hq).symm))
  · have hxr : x.2 r ∈ O := by simpa [T] using hr
    rw [show f k = ∑ q ∈ T, f (z q) from map_sum f z T]
    exact O.sub_mem hxr (O.sum_mem (fun q hq => hoff q r (fun he => hr (he ▸ hq))))

theorem principalSubgroup_sup_SAdeleRingBase_empty_iff (x : AdeleRing (𝓞 K) K) :
    x ∈ principalSubgroup (𝓞 K) K ⊔ (SAdeleRingBase K ∅).toAddSubgroup ↔
      ∃ k : K, ∃ y ∈ SAdeleRingBase K ∅, algebraMap K (AdeleRing (𝓞 K) K) k + y = x := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨k,rfl⟩,y,hy,h⟩
    exact ⟨k,y,hy,h⟩
  · rintro ⟨k,y,hy,h⟩
    exact ⟨_,⟨k,rfl⟩,y,hy,h⟩

end AdeleRing

end NumberField
