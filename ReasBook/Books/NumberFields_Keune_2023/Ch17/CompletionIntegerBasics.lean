/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

@[expose] public section

noncomputable section

open IsDedekindDomain Filter
open scoped WithZero NumberField Topology

namespace NumberField.Ramification

section
variable {L : Type*} [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L))

/-- The valuation of a global integer in the completion equals its prime-adic valuation. -/
theorem completionIntegerValuation (r : 𝓞 L) :
    Valued.v (algebraMap (𝓞 L) (q.adicCompletion L) r) = q.intValuation r := by
  calc
    _ = Valued.v (algebraMap L (q.adicCompletion L) (algebraMap (𝓞 L) L r)) :=
      congrArg _ (IsScalarTower.algebraMap_apply (𝓞 L) L (q.adicCompletion L) r)
    _ = q.valuation L (algebraMap (𝓞 L) L r) := q.valuedAdicCompletion_eq_valuation' _
    _ = _ := q.valuation_of_algebraMap (K := L) r

/-- The valuation balls at the prime are precisely the powers of the maximal ideal. -/
theorem mem_completionMaximalIdeal_pow_iff (n : ℕ) (x : q.adicCompletionIntegers L) :
    x ∈ IsLocalRing.maximalIdeal (q.adicCompletionIntegers L) ^ n ↔
      Valued.v (x : q.adicCompletion L) ≤ WithZero.exp (-(n : ℤ)) := by
  let E := q.adicCompletion L
  let O := q.adicCompletionIntegers L
  let V : Valuation E ℤᵐ⁰ := Valued.v
  obtain ⟨π, hπ⟩ := q.intValuation_exists_uniformizer
  let t : O := ⟨algebraMap (𝓞 L) E π, q.coe_mem_adicCompletionIntegers π⟩
  have ht : V (t : E) = WithZero.exp (-1 : ℤ) := (completionIntegerValuation q π).trans hπ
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

/-- The global integers are dense in the local integer ring in the completion topology. -/
theorem adicCompletionIntegers_eq_closure_globalIntegers :
    (q.adicCompletionIntegers L : Set (q.adicCompletion L)) =
      closure (Set.range (algebraMap (𝓞 L) (q.adicCompletion L))) := by
  let E := q.adicCompletion L
  let V : Valuation E ℤᵐ⁰ := Valued.v
  let e := algebraMap L E
  let f := algebraMap (𝓞 L) E
  have hf (r : 𝓞 L) : f r = e (algebraMap (𝓞 L) L r) :=
    IsScalarTower.algebraMap_apply (𝓞 L) L E r
  have he (y : L) : V (e y) = q.valuation L y := q.valuedAdicCompletion_eq_valuation' y
  let O : Set E := q.adicCompletionIntegers L
  have hopen : IsOpen O := Valued.isOpen_valuationSubring E
  apply Set.Subset.antisymm _ (closure_minimal _ (Valued.isClosed_valuationSubring E))
  · intro x hx
    rw [mem_closure_iff_nhds]
    intro s hs
    obtain ⟨u, hu⟩ := Valued.mem_nhds.mp hs
    let B : Set E := {y | V.restrict (y - x) < u.val}
    let γ : (ℤᵐ⁰)ˣ := Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := MonoidWithZeroHom.ofClass V)).toMonoidHom u
    have hV {y : E} : y ∈ B ↔ V (y - x) < γ.val :=
      Valuation.restrict_lt_iff_lt_embedding V
    have hB : B ∈ 𝓝 x := Valued.mem_nhds.mpr ⟨u, Set.Subset.rfl⟩
    obtain ⟨y, hyB, hyO⟩ := (q.denseRange_algebraMap L).mem_nhds (inter_mem hB (hopen.mem_nhds hx))
    have hyO' : q.valuation L y ≤ 1 := by
      change V (e y) ≤ 1 at hyO
      rwa [he] at hyO
    obtain ⟨r, hr⟩ := q.exists_valuation_sub_lt_of_integer hyO' γ
    have hr' : V (f r - e y) < γ.val := by rwa [hf, ← map_sub e, he]
    have hnear : V (f r - x) < γ.val := by
      rw [← sub_add_sub_cancel (f r) (e y) x]
      exact (V.map_add _ _).trans_lt (max_lt hr' (hV.1 hyB))
    exact ⟨f r, hu (hV.2 hnear), ⟨r, rfl⟩⟩
  · rintro _ ⟨r, rfl⟩
    exact q.coe_mem_adicCompletionIntegers r

end

end NumberField.Ramification
