/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.UniformSpace.Completion
public import NumberFields_Keune_2023.Ch10.Corollary_10_84_Residue

/-! # Proposition 10.33 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Valued WithZero

universe u

namespace Valued

variable (K : Type u) [Field K] [Valued K ℤᵐ⁰]

def completionImageOfMaximalIdealPow (n : ℕ) : Ideal 𝒪[UniformSpace.Completion K] :=
  (𝓂[K] ^ n).map (integerHomCompletion K)

theorem integerHomCompletion_mem_maximalIdeal_iff (x : 𝒪[K]) :
    integerHomCompletion K x ∈ 𝓂[UniformSpace.Completion K] ↔ x ∈ 𝓂[K] := by
  change ¬ IsUnit (integerHomCompletion K x) ↔ ¬ IsUnit x
  apply not_congr
  refine ⟨fun h => ?_, fun h => h.map (integerHomCompletion K)⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  have he : ((x : K) : UniformSpace.Completion K) * (y : UniformSpace.Completion K) = 1 :=
    congrArg (fun t : 𝒪[UniformSpace.Completion K] => (t : UniformSpace.Completion K)) hy
  have hv : v (x : K) * v (y : UniformSpace.Completion K) = 1 := by
    rw [← Valued.valuedCompletion_apply, ← map_mul, he, map_one]
  have hx : (x : K) ≠ 0 := by
    intro hx
    rw [hx, map_zero, zero_mul] at hv
    exact zero_ne_one hv
  have hi : v ((x : K)⁻¹) ≤ 1 := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right hv]
    exact y.property
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨(x : K)⁻¹, hi⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ hx

theorem power_quotient_map_le (n : ℕ) :
    𝓂[K] ^ n ≤ Ideal.comap (integerHomCompletion K) (𝓂[UniformSpace.Completion K] ^ n) := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow]
  have h : Ideal.map (integerHomCompletion K) (𝓂[K]) ≤ 𝓂[UniformSpace.Completion K] := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (integerHomCompletion_mem_maximalIdeal_iff K x).mpr hx
  exact Ideal.pow_right_mono h n

def powerQuotientMapCompletion (n : ℕ) :
    𝒪[K] ⧸ 𝓂[K] ^ n →+* 𝒪[UniformSpace.Completion K] ⧸ 𝓂[UniformSpace.Completion K] ^ n :=
  Ideal.quotientMap (𝓂[UniformSpace.Completion K] ^ n) (integerHomCompletion K)
    (power_quotient_map_le K n)

/-- The map `R/𝔭ⁿ → R̂/𝔭̂ⁿ` sends the class of `x : R` to the class of `integerHomCompletion K x` in
`R̂/𝔭̂ⁿ`. -/
theorem powerQuotientMapCompletion_mk (n : ℕ) (x : 𝒪[K]) :
    powerQuotientMapCompletion K n (Ideal.Quotient.mk (𝓂[K] ^ n) x) =
      Ideal.Quotient.mk (𝓂[UniformSpace.Completion K] ^ n) (integerHomCompletion K x) := by
  rfl

theorem integerHomCompletion_mem_maximalIdeal_pow_iff (n : ℕ) (x : 𝒪[K]) :
    integerHomCompletion K x ∈ 𝓂[UniformSpace.Completion K] ^ n ↔ x ∈ 𝓂[K] ^ n := by
  classical
  let f := integerHomCompletion K
  have hf (a : 𝒪[K]) : v (↑(f a) : UniformSpace.Completion K) = v (a : K) := by
    change v (((a : K) : UniformSpace.Completion K)) = _
    rw [Valued.valuedCompletion_apply]
  have hdvd (a b : 𝒪[K]) (h : v (a : K) ≤ v (b : K)) : b ∣ a := by
    by_cases hb : (b : K) = 0
    · rw [hb, map_zero] at h
      have ha : (a : K) = 0 := by
        by_contra hn
        exact ((Valued.v.ne_zero_iff).2 hn) (le_antisymm h zero_le)
      have ha' : a = 0 := Subtype.ext ha
      rw [ha']
      exact dvd_zero _
    · have hi : v ((a : K) / (b : K)) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm ((Valued.v.ne_zero_iff).2 hb)))).mpr h
      refine ⟨⟨(a : K) / (b : K), hi⟩, ?_⟩
      apply Subtype.ext
      change (a : K) = (b : K) * ((a : K) / (b : K))
      rw [mul_div_cancel₀ _ hb]
  have hs : {z : UniformSpace.Completion K | v z < 1} ∈ nhds (0 : UniformSpace.Completion K) := by
    apply Valued.mem_nhds_zero.mpr
    refine ⟨1, ?_⟩
    intro z hz
    simpa using hz
  have hsmall (z : 𝒪[UniformSpace.Completion K]) (hz : v (z : UniformSpace.Completion K) < 1) : z ∈ 𝓂[UniformSpace.Completion K] := by
    change ¬ IsUnit z
    intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    have he : (z : UniformSpace.Completion K) * (w : UniformSpace.Completion K) = 1 := congrArg (fun t : 𝒪[UniformSpace.Completion K] => (t : UniformSpace.Completion K)) hw
    have hv : v (z : UniformSpace.Completion K) * v (w : UniformSpace.Completion K) = 1 := by
      rw [← map_mul, he, map_one]
    exact (ne_of_lt ((mul_le_of_le_one_right zero_le w.property).trans_lt hz)) hv
  have hfactor (y : 𝒪[UniformSpace.Completion K]) (hy : y ∈ 𝓂[UniformSpace.Completion K]) : ∃ a : 𝒪[K], a ∈ 𝓂[K] ∧ f a ∣ y := by
    by_cases hy0 : (y : UniformSpace.Completion K) = 0
    · have he : y = 0 := Subtype.ext hy0
      exact ⟨0, Ideal.zero_mem _, he ▸ dvd_zero _⟩
    let g : UniformSpace.Completion K → UniformSpace.Completion K := fun b => ((y : UniformSpace.Completion K) - b) * (y : UniformSpace.Completion K)⁻¹
    have hg : ContinuousAt g (y : UniformSpace.Completion K) := by
      unfold g
      fun_prop
    have hn : g ⁻¹' {z : UniformSpace.Completion K | v z < 1} ∈ nhds (y : UniformSpace.Completion K) := by
      apply hg.preimage_mem_nhds
      simpa [g] using hs
    obtain ⟨_, hb, b, rfl⟩ := mem_closure_iff_nhds.mp (UniformSpace.Completion.denseRange_coe (y : UniformSpace.Completion K)) _ hn
    change v (g (b : UniformSpace.Completion K)) < 1 at hb
    let z : 𝒪[UniformSpace.Completion K] := ⟨g (b : UniformSpace.Completion K), hb.le⟩
    have hz : z ∈ 𝓂[UniformSpace.Completion K] := hsmall z hb
    have hu : IsUnit (1 - z) := by
      by_contra hnu
      have hm : 1 - z ∈ 𝓂[UniformSpace.Completion K] := hnu
      have h1 := (𝓂[UniformSpace.Completion K]).add_mem hm hz
      rw [sub_add_cancel] at h1
      exact (show ¬ IsUnit (1 : 𝒪[UniformSpace.Completion K]) from h1) isUnit_one
    have he : (↑(y * (1 - z)) : UniformSpace.Completion K) = (b : UniformSpace.Completion K) := by
      change (y : UniformSpace.Completion K) * (1 - (((y : UniformSpace.Completion K) - (b : UniformSpace.Completion K)) * (y : UniformSpace.Completion K)⁻¹)) = _
      rw [mul_sub, mul_one, mul_left_comm (y : UniformSpace.Completion K) ((y : UniformSpace.Completion K) - (b : UniformSpace.Completion K)), mul_inv_cancel₀ hy0, mul_one, sub_sub_cancel]
    have hb' : v b ≤ 1 := by
      rw [← Valued.valuedCompletion_apply, ← he]
      exact (y * (1 - z)).property
    let a : 𝒪[K] := ⟨b, hb'⟩
    have ha : f a = y * (1 - z) := Subtype.ext he.symm
    refine ⟨a, ?_, ?_⟩
    · apply (integerHomCompletion_mem_maximalIdeal_iff K a).mp
      change f a ∈ 𝓂[UniformSpace.Completion K]
      rw [ha]
      exact Ideal.mul_mem_right _ _ hy
    · obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
      refine ⟨w, ?_⟩
      rw [ha, mul_assoc, hw, mul_one]
  have hgen : ∀ m : ℕ, ∀ y : 𝒪[UniformSpace.Completion K], y ∈ 𝓂[UniformSpace.Completion K] ^ m → ∃ a : 𝒪[K], a ∈ 𝓂[K] ^ m ∧ f a ∣ y := by
    intro m
    induction m with
    | zero =>
      intro y _
      refine ⟨1, ?_, ?_⟩
      · simp
      · rw [map_one]
        exact one_dvd _
    | succ m ih =>
      intro y hy
      rw [pow_succ] at hy ⊢
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro p hp q hq
        obtain ⟨a, ha, ha'⟩ := ih p hp
        obtain ⟨b, hb, hb'⟩ := hfactor q hq
        refine ⟨a * b, Ideal.mul_mem_mul ha hb, ?_⟩
        rw [map_mul]
        exact mul_dvd_mul ha' hb'
      · intro p q hp hq
        obtain ⟨a, ha, ha'⟩ := hp
        obtain ⟨b, hb, hb'⟩ := hq
        rcases le_total (v (a : K)) (v (b : K)) with h | h
        · exact ⟨b, hb, dvd_add (dvd_trans (map_dvd f (hdvd a b h)) ha') hb'⟩
        · exact ⟨a, ha, dvd_add ha' (dvd_trans (map_dvd f (hdvd b a h)) hb')⟩
  constructor
  · intro hx
    obtain ⟨a, ha, z, hz⟩ := hgen n (f x) hx
    have hv : v (x : K) ≤ v (a : K) := by
      rw [← hf x, ← hf a, hz]
      change v ((↑(f a) : UniformSpace.Completion K) * (z : UniformSpace.Completion K)) ≤ _
      rw [map_mul]
      exact mul_le_of_le_one_right zero_le z.property
    obtain ⟨b, hb⟩ := hdvd x a hv
    rw [hb]
    exact Ideal.mul_mem_right _ _ ha
  · intro hx
    have hle : Ideal.map f (𝓂[K]) ≤ 𝓂[UniformSpace.Completion K] := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      exact (integerHomCompletion_mem_maximalIdeal_iff K a).mpr ha
    have hle' : Ideal.map f (𝓂[K] ^ n) ≤ 𝓂[UniformSpace.Completion K] ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hle n
    exact hle' (Ideal.mem_map_of_mem f hx)

theorem exists_integerHomCompletion_sub_mem_maximalIdeal_pow (n : ℕ)
    (α : 𝒪[UniformSpace.Completion K]) :
    ∃ a : 𝒪[K],
      α - integerHomCompletion K a ∈ 𝓂[UniformSpace.Completion K] ^ n := by
  classical
  have hs : {z : UniformSpace.Completion K | v z < 1} ∈ nhds (0 : UniformSpace.Completion K) := by
    apply Valued.mem_nhds_zero.mpr
    refine ⟨1, ?_⟩
    intro z hz
    simpa using hz
  have hsmall (z : 𝒪[UniformSpace.Completion K]) (hz : v (z : UniformSpace.Completion K) < 1) : z ∈ 𝓂[UniformSpace.Completion K] := by
    change ¬ IsUnit z
    intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    have he : (z : UniformSpace.Completion K) * (w : UniformSpace.Completion K) = 1 := congrArg (fun t : 𝒪[UniformSpace.Completion K] => (t : UniformSpace.Completion K)) hw
    have hv : v (z : UniformSpace.Completion K) * v (w : UniformSpace.Completion K) = 1 := by
      rw [← map_mul, he, map_one]
    exact (ne_of_lt ((mul_le_of_le_one_right zero_le w.property).trans_lt hz)) hv
  have hd : ∃ d : 𝒪[UniformSpace.Completion K], (d : UniformSpace.Completion K) ≠ 0 ∧ ∀ z : 𝒪[UniformSpace.Completion K], z ∈ 𝓂[UniformSpace.Completion K] → d * z ∈ 𝓂[UniformSpace.Completion K] ^ n := by
    by_cases h : ∃ t : 𝒪[UniformSpace.Completion K], t ∈ 𝓂[UniformSpace.Completion K] ∧ t ≠ 0
    · obtain ⟨t, ht, ht0⟩ := h
      refine ⟨t ^ n, ?_, ?_⟩
      · change (t : UniformSpace.Completion K) ^ n ≠ 0
        exact pow_ne_zero _ (fun e => ht0 (Subtype.ext e))
      · intro z _
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht n)
    · refine ⟨1, one_ne_zero, ?_⟩
      intro z hz
      have he : z = 0 := by
        by_contra hn
        exact h ⟨z, hz, hn⟩
      rw [he, mul_zero]
      exact Ideal.zero_mem _
  obtain ⟨d, hd0, hd⟩ := hd
  let g : UniformSpace.Completion K → UniformSpace.Completion K := fun b => ((α : UniformSpace.Completion K) - b) * (d : UniformSpace.Completion K)⁻¹
  have hg : ContinuousAt g (α : UniformSpace.Completion K) := by
    unfold g
    fun_prop
  have hn : g ⁻¹' {z : UniformSpace.Completion K | v z < 1} ∈ nhds (α : UniformSpace.Completion K) := by
    apply hg.preimage_mem_nhds
    simpa [g] using hs
  obtain ⟨_, hb, b, rfl⟩ := mem_closure_iff_nhds.mp (UniformSpace.Completion.denseRange_coe (α : UniformSpace.Completion K)) _ hn
  change v (g (b : UniformSpace.Completion K)) < 1 at hb
  let z : 𝒪[UniformSpace.Completion K] := ⟨g (b : UniformSpace.Completion K), hb.le⟩
  have he : (d : UniformSpace.Completion K) * (z : UniformSpace.Completion K) = (α : UniformSpace.Completion K) - (b : UniformSpace.Completion K) := by
    change (d : UniformSpace.Completion K) * (((α : UniformSpace.Completion K) - (b : UniformSpace.Completion K)) * (d : UniformSpace.Completion K)⁻¹) = _
    rw [mul_left_comm, mul_inv_cancel₀ hd0, mul_one]
  have he' : (↑(α - d * z) : UniformSpace.Completion K) = (b : UniformSpace.Completion K) := by
    change (α : UniformSpace.Completion K) - (d : UniformSpace.Completion K) * (z : UniformSpace.Completion K) = _
    rw [he, sub_sub_cancel]
  have hb' : v b ≤ 1 := by
    rw [← Valued.valuedCompletion_apply, ← he']
    exact (α - d * z).property
  let a : 𝒪[K] := ⟨b, hb'⟩
  refine ⟨a, ?_⟩
  have ha : integerHomCompletion K a = α - d * z := by
    apply Subtype.ext
    exact he'.symm
  rw [ha, sub_sub_cancel]
  exact hd z (hsmall z hb)

theorem injective_powerQuotientMapCompletion (n : ℕ) :
    Function.Injective (powerQuotientMapCompletion K n) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [powerQuotientMapCompletion_mk, powerQuotientMapCompletion_mk] at hab
  apply Ideal.Quotient.eq.mpr
  apply (integerHomCompletion_mem_maximalIdeal_pow_iff K n (x - y)).mp
  rw [map_sub]
  exact Ideal.Quotient.eq.mp hab

theorem surjective_powerQuotientMapCompletion (n : ℕ) :
    Function.Surjective (powerQuotientMapCompletion K n) := by
  intro y
  obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := exists_integerHomCompletion_sub_mem_maximalIdeal_pow K n α
  refine ⟨Ideal.Quotient.mk (𝓂[K] ^ n) a, ?_⟩
  rw [powerQuotientMapCompletion_mk]
  exact (Ideal.Quotient.eq.mpr ha).symm

noncomputable def powerQuotientEquivCompletion (n : ℕ) :
    (𝒪[K] ⧸ 𝓂[K] ^ n) ≃+* (𝒪[UniformSpace.Completion K] ⧸ 𝓂[UniformSpace.Completion K] ^ n) :=
  RingEquiv.ofBijective (powerQuotientMapCompletion K n)
    ⟨injective_powerQuotientMapCompletion K n, surjective_powerQuotientMapCompletion K n⟩

theorem powerQuotientEquivCompletion_mk (n : ℕ) (x : 𝒪[K]) :
    powerQuotientEquivCompletion K n (Ideal.Quotient.mk (𝓂[K] ^ n) x) =
      Ideal.Quotient.mk (𝓂[UniformSpace.Completion K] ^ n) (integerHomCompletion K x) :=
  powerQuotientMapCompletion_mk K n x

end Valued
