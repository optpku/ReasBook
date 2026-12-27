/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_27
public import NumberFields_Keune_2023.Ch17.AdicCompletionLocalField
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public noncomputable section
universe u
open scoped NumberField WithZero ValuativeRel Topology
open IsDedekindDomain IsLocalRing Filter
namespace NumberField.NFPowersGlobal
open Ramification
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

set_option maxHeartbeats 1800000 in
lemma residue_card :
    Nat.card (ResidueField (p.adicCompletionIntegers K)) = p.asIdeal.absNorm := by
  let E := p.adicCompletion K
  let O := p.adicCompletionIntegers K
  let V : Valuation E ℤᵐ⁰ := Valued.v
  let f := algebraMap (𝓞 K) O
  let g := (residue O).comp f
  have hker : RingHom.ker g = p.asIdeal := by
    ext r
    change Ideal.Quotient.mk (maximalIdeal O) (f r) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine (Valuation.mem_maximalIdeal_iff E V).trans ?_
    change V (algebraMap (𝓞 K) E r) < 1 ↔ _
    rw [completionIntegerValuation p,p.intValuation_lt_one_iff_mem]
  have hsur : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : (x : E) ∈ closure (Set.range (algebraMap (𝓞 K) E)) := by
      rw [← adicCompletionIntegers_eq_closure_globalIntegers p]
      exact x.property
    let B := {z : E | V.restrict (z - (x : E)) < 1}
    have hB : B ∈ 𝓝 (x : E) := Valued.mem_nhds.mpr ⟨1, Set.Subset.rfl⟩
    obtain ⟨_, hb, r, rfl⟩ := mem_closure_iff_nhds.mp hx B hB
    refine ⟨r, Ideal.Quotient.eq.mpr ?_⟩
    apply (Valuation.mem_maximalIdeal_iff E V).mpr
    change V (algebraMap (𝓞 K) E r - (x : E)) < 1
    change V.restrict (algebraMap (𝓞 K) E r - (x : E)) < 1 at hb
    rw [← map_one V.restrict] at hb
    simpa only [map_one] using V.restrict_lt_iff.mp hb
  exact Nat.card_congr ((RingHom.quotientKerEquivOfSurjective hsur).symm.trans
    (Ideal.quotEquivOfEq hker)).toEquiv

set_option maxHeartbeats 1800000 in
lemma adic_card {n : ℕ} (hn : 0 < n) :
    Nat.card (p.adicCompletionIntegers K ⧸ Ideal.span {(n : p.adicCompletionIntegers K)}) =
      (p.maxPowDividing (Ideal.span {(n : 𝓞 K)})).absNorm := by
  let O := p.adicCompletionIntegers K
  let k := (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {(n : 𝓞 K)})).factors
  have hn' : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : Valued.v (algebraMap O (p.adicCompletion K) (n : O)) =
      WithZero.exp (-(k:ℤ)) := by
    rw [map_natCast,← map_natCast (algebraMap (𝓞 K) (p.adicCompletion K)),completionIntegerValuation]
    exact p.intValuation_if_neg hn'
  have hi : Ideal.span {(n:O)} = (maximalIdeal O) ^ k := by
    ext x
    rw [Ideal.mem_span_singleton,(HeightOneSpectrum.adicCompletionIntegers.integers K p).dvd_iff_le,
        he,mem_completionMaximalIdeal_pow_iff]
    rfl
  have hm : maximalIdeal O ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  change Nat.card (O ⧸ Ideal.span {(n : O)}) = (p.asIdeal ^ k).absNorm
  rw [hi,map_pow,← residue_card p]
  exact cardQuot_pow_of_prime hm

lemma cardinal_by_ideal (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {n : ℕ} (hn : (n : E) ≠ 0) :
    residueValuationPower E (valuationOfNat E n) =
      Nat.card (𝒪[E] ⧸ Ideal.span {(n : 𝒪[E])}) := by
  rw [valuationOfNat_of_natCast_ne_zero E n
    ((map_ne_zero _).mpr hn)]
  have hne : 𝓂[E] ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  exact (cardQuot_pow_of_prime hne).symm

set_option maxHeartbeats 1800000 in
lemma local_card {n : ℕ} (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) :
    Nat.card (unitsModNthPowers (p.adicCompletion K) n) =
      n ^ 2 * (p.maxPowDividing (Ideal.span {(n : 𝓞 K)})).absNorm := by
  let E := p.adicCompletion K
  let V : Valuation E ℤᵐ⁰ := Valued.v
  letI : ValuativeRel E := ValuativeRel.ofValuation V
  letI := adicCompletion_isNonarchimedeanLocalField p
  have he : (ValuativeRel.valuation E).valuationSubring = p.adicCompletionIntegers K := by
    haveI : V.Compatible := ⟨fun _ _ => Iff.rfl⟩
    ext x
    change ValuativeRel.valuation E x ≤ 1 ↔ V x ≤ 1
    exact ((ValuativeRel.valuation E).vle_one_iff).symm.trans (V.vle_one_iff)
  obtain ⟨ζ,hζ⟩ := hζ
  have hp := (mem_primitiveRoots hn).mp hζ
  have hp' : (primitiveRoots n E).Nonempty :=
    ⟨_,(mem_primitiveRoots hn).mpr (hp.map_of_injective (algebraMap K E).injective)⟩
  have h0 : (n : E) ≠ 0 := by
    rw [← map_natCast (algebraMap K E)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  rw [card_unitsModNthPowers_eq_pow_residue_valuation E n hn.ne' hp',cardinal_by_ideal E h0]
  change n ^ 2 * Nat.card ((ValuativeRel.valuation E).valuationSubring ⧸
    Ideal.span {(n : (ValuativeRel.valuation E).valuationSubring)}) = _
  rw [he,adic_card p hn]

end NumberField.NFPowersGlobal
