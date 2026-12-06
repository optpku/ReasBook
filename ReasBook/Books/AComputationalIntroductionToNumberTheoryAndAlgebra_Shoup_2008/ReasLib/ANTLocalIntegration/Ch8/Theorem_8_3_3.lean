/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_3_MassFunction
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.ENNReal.BigOperators

/-!
# Theorem 8.3.3: independence from singleton joint masses

Source Theorem 8.6 of §8.3. Let `X : Ω → S` and `Y : Ω → T` be random variables whose images are
the finite sets `S` and `T` (here `ProbabilityTheory.rvImage X = (Set.univ : Set S)` and
`ProbabilityTheory.rvImage Y = (Set.univ : Set T)`). Suppose `f : S → ℝ≥0∞` and `g : T → ℝ≥0∞` satisfy the
normalization (8.14)

  `∑ s ∈ S, f s = 1`,  `∑ t ∈ T, g t = 1`,

and that for all `s ∈ S` and `t ∈ T` the singleton joint masses factor as in (8.15)

  `μ (rvEvent X s ∩ rvEvent Y t) = f s * g t`.

Then `X` and `Y` are independent (`ProbabilityTheory.IndepFun X Y μ`), the law of `X` is the
measure `μf` read off from `f` (`ProbabilityTheory.HasLaw X μf μ`, i.e. `μ.map X = μf`), and the
law of `Y` is the measure `μg` read off from `g`.

The source's function `f : S → [0,1]` is recorded as the distribution of the discrete random
variable `X`: the explicit probability mass function `pMFOfSum S f hfsum : PMF S` is mathlib's
`PMF.ofFintype` applied to `f s : ℝ≥0∞` and the normalization `∑ s, f s = 1` (8.14), so that
`HasLaw X (pMFOfSum S f hfsum).toMeasure` says `μ.map X` is that mass function read as a measure.
Likewise `HasLaw Y (pMFOfSum T g hgsum).toMeasure` records that the distribution of `Y` is `g`.

The source's range condition `f, g ⊆ [0,1]` is recovered from the hypotheses rather than added
separately: the concluded law `HasLaw X (pMFOfSum S f hfsum).toMeasure μ` says the singleton
masses `f s` are probabilities `μ.map X {s}` of a probability measure, hence `f s ≤ μ Set.univ = 1`
(the same for `g t`), and `pMFOfSum_apply` shows these masses are carried verbatim. No range
hypothesis is needed.

The reusable finite mass function `pMFOfSum` and its companion live in
`Ch8/Theorem_8_3_3_MassFunction.lean`, which is imported directly below.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

variable {Ω : Type u_1} {S : Type u_2} {T : Type u_3}
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  [Fintype S] [Fintype T]
  {X : Ω → S} {Y : Ω → T} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Theorem 8.3.3 (source Theorem 8.6). Let `X : Ω → S` and `Y : Ω → T` be random
variables with image sets `S` and `T` (`rvImage X = (Set.univ : Set S)`, `rvImage Y = (Set.univ : Set T)`); measurability of
`X` and `Y` (`hmX : Measurable X`, `hmY : Measurable Y`) is the source's random-variable
condition. Let
`f : S → ℝ≥0∞`, `g : T → ℝ≥0∞` satisfy the normalization (8.14) `∑ s, f s = 1`,
`∑ t, g t = 1` and the singleton
joint-mass factorization (8.15) `μ (rvEvent X s ∩ rvEvent Y t) = f s * g t` for all `s`, `t`. Then
`X` and `Y` are independent (`IndepFun X Y μ`), the distribution of `X` is `f`, i.e.
`HasLaw X (pMFOfSum S f hfsum).toMeasure μ`, and the distribution of `Y` is `g`, i.e.
`HasLaw Y (pMFOfSum T g hgsum).toMeasure μ`. -/
theorem theorem_8_3_3_indepFun_of_singleton_factorization {f : S → ℝ≥0∞} {g : T → ℝ≥0∞}
    (hXimg : rvImage X = (Set.univ : Set S)) (hYimg : rvImage Y = (Set.univ : Set T)) (hmX : Measurable X) (hmY : Measurable Y)
    (hfsum : ∑ s, f s = 1) (hgsum : ∑ t, g t = 1)
    (hjoint : ∀ s, ∀ t, μ (rvEvent X s ∩ rvEvent Y t) = f s * g t) :
    IndepFun X Y μ ∧ HasLaw X (pMFOfSum S f hfsum).toMeasure μ ∧
      HasLaw Y (pMFOfSum T g hgsum).toMeasure μ := by
        let mS := (pMFOfSum S f hfsum).toMeasure
        let mT := (pMFOfSum T g hgsum).toMeasure
        let P := fun ω => (X ω, Y ω)
        have hmP : Measurable P := hmX.prodMk hmY
        have hpair : μ.map P = mS.prod mT := by
          apply Measure.ext_of_singleton
          rintro ⟨s, t⟩
          rw [Measure.map_apply hmP (measurableSet_singleton _)]
          have hleft : P ⁻¹' {(s, t)} = rvEvent X s ∩ rvEvent Y t := by
            ext ω
            simp [P, rvEvent]
          have hright : ({(s, t)} : Set (S × T)) = {s} ×ˢ {t} := by
            ext y
            simp
          rw [hleft, hjoint, hright, Measure.prod_prod]
          rw [show mS {s} = f s by
            exact (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).trans rfl]
          rw [show mT {t} = g t by
            exact (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).trans rfl]
        have hmS : IsProbabilityMeasure mS := by
          dsimp only [mS]
          infer_instance
        have hmT : IsProbabilityMeasure mT := by
          dsimp only [mT]
          infer_instance
        have hS : μ.map X = mS := by
          rw [show X = Prod.fst ∘ P from rfl, ← Measure.map_map measurable_fst hmP,
            hpair, Measure.map_fst_prod, measure_univ, one_smul]
        have hT : μ.map Y = mT := by
          rw [show Y = Prod.snd ∘ P from rfl, ← Measure.map_map measurable_snd hmP,
            hpair, Measure.map_snd_prod, measure_univ, one_smul]
        refine ⟨(indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).2 ?_, ⟨hmX.aemeasurable, hS⟩, ⟨hmY.aemeasurable, hT⟩⟩
        rw [hS, hT]
        exact hpair

/-- The independence clause of Theorem 8.3.3: normalized marginal weights whose singleton joint
masses factor force `X ⟂ᵢ[μ] Y`. -/
theorem indepFun_of_singleton_factorization {f : S → ℝ≥0∞} {g : T → ℝ≥0∞}
    (hXimg : rvImage X = (Set.univ : Set S)) (hYimg : rvImage Y = (Set.univ : Set T)) (hmX : Measurable X) (hmY : Measurable Y)
    (hfsum : ∑ s, f s = 1) (hgsum : ∑ t, g t = 1)
    (hjoint : ∀ s, ∀ t, μ (rvEvent X s ∩ rvEvent Y t) = f s * g t) :
    IndepFun X Y μ := (theorem_8_3_3_indepFun_of_singleton_factorization hXimg hYimg hmX hmY hfsum hgsum hjoint).1

/-- The left marginal clause of Theorem 8.3.3: the law of `X` is the measure of the mass function
`pMFOfSum S f hfsum` built from `f`. -/
theorem hasLaw_of_singleton_factorization_left {f : S → ℝ≥0∞} {g : T → ℝ≥0∞}
    (hXimg : rvImage X = (Set.univ : Set S)) (hYimg : rvImage Y = (Set.univ : Set T)) (hmX : Measurable X) (hmY : Measurable Y)
    (hfsum : ∑ s, f s = 1) (hgsum : ∑ t, g t = 1)
    (hjoint : ∀ s, ∀ t, μ (rvEvent X s ∩ rvEvent Y t) = f s * g t) :
    HasLaw X (pMFOfSum S f hfsum).toMeasure μ := (theorem_8_3_3_indepFun_of_singleton_factorization hXimg hYimg hmX hmY hfsum hgsum hjoint).2.1

/-- The right marginal clause of Theorem 8.3.3: the law of `Y` is the measure of the mass function
`pMFOfSum T g hgsum` built from `g`. -/
theorem hasLaw_of_singleton_factorization_right {f : S → ℝ≥0∞} {g : T → ℝ≥0∞}
    (hXimg : rvImage X = (Set.univ : Set S)) (hYimg : rvImage Y = (Set.univ : Set T)) (hmX : Measurable X) (hmY : Measurable Y)
    (hfsum : ∑ s, f s = 1) (hgsum : ∑ t, g t = 1)
    (hjoint : ∀ s, ∀ t, μ (rvEvent X s ∩ rvEvent Y t) = f s * g t) :
    HasLaw Y (pMFOfSum T g hgsum).toMeasure μ := (theorem_8_3_3_indepFun_of_singleton_factorization hXimg hYimg hmX hmY hfsum hgsum hjoint).2.2

end ProbabilityTheory
