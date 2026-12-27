/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public noncomputable section

open IsDedekindDomain
open scoped WithZero
namespace NumberFieldText.Ch17.Contraction

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
    (L : Type*) [Field L] [Algebra S L] [IsFractionRing S L] (q : HeightOneSpectrum S)

/-- The valuation of a global integer in the completion equals its prime-adic valuation. -/
theorem completionIntegerValuation (r : S) :
    Valued.v (algebraMap S (q.adicCompletion L) r) = q.intValuation r := by
  calc
    _ = Valued.v (algebraMap L (q.adicCompletion L) (algebraMap S L r)) :=
      congrArg _ (IsScalarTower.algebraMap_apply S L (q.adicCompletion L) r)
    _ = q.valuation L (algebraMap S L r) := q.valuedAdicCompletion_eq_valuation' _
    _ = _ := q.valuation_of_algebraMap (K := L) r

/-- The valuation balls at the prime are precisely the powers of the maximal ideal. -/
theorem mem_completionMaximalIdeal_pow_iff (n : ℕ) (x : q.adicCompletionIntegers L) :
    x ∈ IsLocalRing.maximalIdeal (q.adicCompletionIntegers L) ^ n ↔
      Valued.v (x : q.adicCompletion L) ≤ WithZero.exp (-(n : ℤ)) := by
  let E := q.adicCompletion L
  let O := q.adicCompletionIntegers L
  let V : Valuation E ℤᵐ⁰ := Valued.v
  obtain ⟨π, hπ⟩ := q.intValuation_exists_uniformizer
  let t : O := ⟨algebraMap S E π, q.coe_mem_adicCompletionIntegers π⟩
  have ht : V (t : E) = WithZero.exp (-1 : ℤ) := (completionIntegerValuation L q π).trans hπ
  have hgen : IsLocalRing.maximalIdeal O = Ideal.span {t} := by
    ext a
    rw [IsLocalRing.mem_maximalIdeal, Ideal.mem_span_singleton,
      (HeightOneSpectrum.adicCompletionIntegers.integers L q).dvd_iff_le]
    change ¬ IsUnit a ↔ V (a : E) ≤ V (t : E)
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, ht]
    have ha : V (a : E) ≤ 1 := a.property
    have hstep := WithZero.lt_mul_exp_iff_le (x := V (a : E))
      (y := WithZero.exp (-1 : ℤ)) WithZero.exp_ne_zero
    rw [← WithZero.exp_add] at hstep
    simpa [lt_iff_le_and_ne, ha] using hstep
  change x ∈ IsLocalRing.maximalIdeal O ^ n ↔ _
  rw [hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    (HeightOneSpectrum.adicCompletionIntegers.integers L q).dvd_iff_le]
  change V (x : E) ≤ V ((t : E) ^ n) ↔ _
  rw [map_pow, ht, ← WithZero.exp_nsmul]
  simp [V]

lemma comap_power (n : ℕ) :
    (IsLocalRing.maximalIdeal (q.adicCompletionIntegers L) ^ n).comap
      (algebraMap S (q.adicCompletionIntegers L)) = q.asIdeal ^ n := by
  ext x
  rw [Ideal.mem_comap,mem_completionMaximalIdeal_pow_iff,HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
    q.valuedAdicCompletion_eq_valuation',q.valuation_of_algebraMap,q.intValuation_le_pow_iff_mem]

end NumberFieldText.Ch17.Contraction
