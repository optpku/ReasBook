/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Corollary_17_63_Powers
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public noncomputable section

open IsDedekindDomain
open scoped WithZero
namespace NumberFieldText.Ch17.Contraction

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
    (L : Type*) [Field L] [Algebra S L] [IsFractionRing S L] (q : HeightOneSpectrum S)

/-- Extending a nonzero ideal and contracting it again at q picks out
the q-primary factor, with exactly its original multiplicity. -/
lemma contracted_factor (I : Ideal S) (hI : I ≠ 0) :
    ((I.map (algebraMap S (q.adicCompletionIntegers L))).comap
      (algebraMap S (q.adicCompletionIntegers L))) = q.maxPowDividing I := by
  let O := q.adicCompletionIntegers L
  let f := algebraMap S O
  let P := IsLocalRing.maximalIdeal O
  let n := (Associates.mk q.asIdeal).count (Associates.mk I).factors
  have hJ : I.map f ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hI
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k,hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ ha
  rw [← Ideal.span_singleton_pow,← ha.maximalIdeal_eq] at hk
  have he (b : ℕ) : b ≤ n ↔ b ≤ k := by
    change b ≤ (Associates.mk q.asIdeal).count (Associates.mk I).factors ↔ _
    rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI) q.associates_irreducible,
      ← Associates.mk_pow,Associates.mk_le_mk_iff_dvd,Ideal.dvd_iff_le,
      ← comap_power L q b,← Ideal.map_le_iff_le_comap]
    change I.map f ≤ P ^ b ↔ _
    rw [hk]
    have hd : StrictAnti (fun j : ℕ => P ^ j) :=
      strictAnti_nat_of_succ_lt (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field O))
    exact hd.le_iff_ge
  have hn : k = n := le_antisymm ((he k).mpr le_rfl) ((he n).mp le_rfl)
  change (I.map f).comap f = q.asIdeal ^ n
  rw [hk,hn]
  exact comap_power L q n

end NumberFieldText.Ch17.Contraction
