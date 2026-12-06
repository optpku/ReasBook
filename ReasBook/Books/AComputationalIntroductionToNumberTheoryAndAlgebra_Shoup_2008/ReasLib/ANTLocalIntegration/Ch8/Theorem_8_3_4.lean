/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_3_MassFunction
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.ENNReal.BigOperators

/-!
# Theorem 8.3.4: finite families from singleton joint-mass factorization

Source Theorem 8.7 of §8.3 (file label `Theorem 8.3.4`). Let `{(X i)}_{i ∈ I}` be a finite family
of random variables, where each `X i : Ω → S i` has image `S i`
(`ProbabilityTheory.rvImage (X i) = Set.univ`, i.e. `X i` takes every value in `S i`, as in
Theorem 8.3.3). Let `{f i}_{i ∈ I}` be a family of functions with `f i : S i → [0,1]` and
`∑_{s ∈ S i} f i s = 1`. Further, suppose that for each assignment `s : ∀ i, S i` we have

  `P[⋂ i, (X i = s i)] = ∏ i, f i (s i)`.

Then the family `{(X i)}` is mutually independent and, for each `i`, the distribution of `X i`
is `f i`.

The family is finite and nonempty: this is the source's `n = |I| > 0`. The empty index type is
not covered by the source and is excluded by the `[Nonempty ι]` assumption.

As in Theorem 8.3.3, `f i : S i → [0,1]` is recorded by the explicit probability mass function
`ProbabilityTheory.pMFOfSum (S i) (f i) (hfsum i)`, so that "the distribution of `X i` is `f i`"
becomes `ProbabilityTheory.HasLaw (X i) (pMFOfSum (S i) (f i) (hfsum i)).toMeasure μ`.
"Mutually independent" is mathlib's `ProbabilityTheory.iIndepFun X μ`. The image condition
`rvImage (X i) = Set.univ` is expressed by `Function.Surjective (X i)` (equivalent, since
`rvImage` is `Set.range`, by `Set.range_eq_univ`). The index type is an arbitrary nonempty
finite `ι : Type v` (no order or adjacency is used).

The probability measure `μ` (source `P`) is carried as `[IsProbabilityMeasure μ]`; together with
the factorization hypothesis the singleton masses `f i (s i)` are probabilities, so the weights
`f i : S i → ℝ≥0∞` normalized by `∑ s, f i s = 1` correctly model the source's
`f i : S i → [0,1]`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

variable {ι : Type*} {Ω : Type*} {S : ι → Type*}
  [Fintype ι] [MeasurableSpace Ω] [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSingletonClass (S i)] [∀ i, Fintype (S i)]
  {X : ∀ i, Ω → S i} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem 8.3.4 (source Theorem 8.7). Let `{(X i)}_{i ∈ I}` be a finite nonempty family of
random variables with `X i : Ω → S i` surjective onto `S i` (`hXimg`, the source's
"`X i` has image `S i`") and measurable (`hmX`, the source's random-variable condition). Let
`f i : S i → ℝ≥0∞` satisfy the normalization `∑ s, f i s = 1` for every `i`, and suppose the
singleton joint masses of each full assignment factor as
`μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, f i (s i)`. Then the family is mutually independent
(`iIndepFun X μ`) and for every `i` the distribution of `X i` is `f i`, i.e.
`HasLaw (X i) (pMFOfSum (S i) (f i) (hfsum i)).toMeasure μ`.

The measure `μ` is the source's probability `P` (`[IsProbabilityMeasure μ]`); the factorized
singleton masses are therefore probabilities in `[0,1]`, matching the source's
`f i : S i → [0,1]`. -/
theorem theorem_8_3_4_indepFun_hasLaw_of_joint_singleton_factorization {f : ∀ i, S i → ℝ≥0∞}
    (hmX : ∀ i, Measurable (X i)) (hXimg : ∀ i, Function.Surjective (X i))
    (hfsum : ∀ i, ∑ s, f i s = 1)
    (hjoint : ∀ s : ∀ i, S i, μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, f i (s i)) :
    iIndepFun X μ ∧ ∀ i, HasLaw (X i) (pMFOfSum (S i) (f i) (hfsum i)).toMeasure μ := by
      classical
      let P := fun (ω : Ω) i => X i ω
      let m := fun i => (pMFOfSum (S i) (f i) (hfsum i)).toMeasure
      letI (i : ι) : IsProbabilityMeasure (m i) := by
        dsimp only [m]
        infer_instance
      have hmP : Measurable P := measurable_pi_lambda _ hmX
      have hP : μ.map P = Measure.pi m := by
        apply Measure.ext_of_singleton
        intro v
        rw [Measure.map_apply hmP (measurableSet_singleton _), Measure.pi_singleton]
        have he : P ⁻¹' {v} = ⋂ i, rvEvent (X i) (v i) := by
          ext ω
          simp [rvEvent, P, funext_iff]
        rw [he, hjoint]
        apply Finset.prod_congr rfl
        intro i hi
        symm
        exact (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).trans rfl
      have hm (i : ι) : μ.map (X i) = m i := by
        rw [show X i = Function.eval i ∘ P from rfl,
          ← Measure.map_map (measurable_pi_apply i) hmP, hP]
        exact (MeasureTheory.measurePreserving_eval m i).map_eq
      have hm' : (fun i => μ.map (X i)) = m := funext hm
      refine ⟨(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmX i).aemeasurable)).2 ?_, ?_⟩
      · rw [hm']
        exact hP
      · intro i
        exact ⟨(hmX i).aemeasurable, hm i⟩

/-- Theorem 8.3.4 (1) (source Theorem 8.7), mutual-independence clause: under the same
hypotheses as the main theorem, the finite nonempty family `{(X i)}` is mutually independent. -/
theorem theorem_8_3_4_indepFun_of_joint_singleton_factorization {f : ∀ i, S i → ℝ≥0∞}
    (hmX : ∀ i, Measurable (X i)) (hXimg : ∀ i, Function.Surjective (X i))
    (hfsum : ∀ i, ∑ s, f i s = 1)
    (hjoint : ∀ s : ∀ i, S i, μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, f i (s i)) :
    iIndepFun X μ := (theorem_8_3_4_indepFun_hasLaw_of_joint_singleton_factorization hmX hXimg hfsum hjoint).1

/-- Theorem 8.3.4 (2) (source Theorem 8.7), distribution clause: under the same hypotheses as
the main theorem, for each `i` the distribution of `X i` is `f i`, i.e.
`HasLaw (X i) (pMFOfSum (S i) (f i) (hfsum i)).toMeasure μ`. -/
theorem theorem_8_3_4_hasLaw_of_joint_singleton_factorization {f : ∀ i, S i → ℝ≥0∞}
    (hmX : ∀ i, Measurable (X i)) (hXimg : ∀ i, Function.Surjective (X i))
    (hfsum : ∀ i, ∑ s, f i s = 1)
    (hjoint : ∀ s : ∀ i, S i, μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, f i (s i)) :
    ∀ i, HasLaw (X i) (pMFOfSum (S i) (f i) (hfsum i)).toMeasure μ := (theorem_8_3_4_indepFun_hasLaw_of_joint_singleton_factorization hmX hXimg hfsum hjoint).2

/-- Bridge from the singleton joint-mass factorization to the singleton masses of the marginals:
for each `i` and each value `s : S i` in the image of `X i` (`hXimg`, the source's "`X i` has
image `S i`"), `μ (rvEvent (X i) s)` equals the prescribed weight `f i s`, which via
`pMFOfSum_apply` reads "the distribution of `X i` is `f i`". -/
theorem theorem_8_3_4_rvEvent_measure_eq_of_joint_singleton_factorization
    {f : ∀ i, S i → ℝ≥0∞}
    (hmX : ∀ i, Measurable (X i)) (hXimg : ∀ i, Function.Surjective (X i))
    (hfsum : ∀ i, ∑ s, f i s = 1)
    (hjoint : ∀ s : ∀ i, S i, μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, f i (s i)) :
    ∀ i (s : S i), μ (rvEvent (X i) s) = f i s := by
      intro i s
      have h := theorem_8_3_4_hasLaw_of_joint_singleton_factorization hmX hXimg hfsum hjoint i
      change μ ((X i) ⁻¹' {s}) = f i s
      rw [← Measure.map_apply (hmX i) (measurableSet_singleton _), h.map_eq,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      rfl

end ProbabilityTheory
