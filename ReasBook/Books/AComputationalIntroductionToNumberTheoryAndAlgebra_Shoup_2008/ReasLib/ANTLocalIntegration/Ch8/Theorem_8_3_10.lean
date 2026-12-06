/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_10_UniformShift
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Theorem 8.3.10 — uniform randomness added to an independent finite-valued shift

Source Theorem 8.13 of §8.3. Let `G` be a finite abelian group, `W : Ω → G` uniformly distributed
over `G`, `Z : Ω → U` a random variable with values in a finite type `U`, `σ : U → G` an arbitrary
function, and `Y := W + σ ∘ Z`. If `W` and `Z` are independent, then

* (1) `Y` is uniformly distributed over `G`;
* (2) `Y` and `Z` are independent.

The source endows the finite set `U` only with its natural discrete measurable structure; this is
supplied by the canonical typeclasses `[MeasurableSpace U] [DiscreteMeasurableSpace U]`, so `Z` is
measurable without extra assumptions.

The source is a counting statement over a finite group, so the uniform law is mathlib's
`PMF.uniformOfFintype G` pushed to a measure, and "distributed according to" is
`ProbabilityTheory.HasLaw` against an arbitrary sample law `μ`. The law hypothesis carries
the measurability of `W`, but a uniform law of `W` alone does not force `μ` itself to be a
probability measure, so the mass and joint-mass bridge companions below carry an explicit
`IsProbabilityMeasure μ` assumption. The joint-law companion additionally asks for a.e.
measurability of the joint map `(Y, Z)`. Nonemptiness of `G` is needed only to build
`PMF.uniformOfFintype G`, so it is derived from the `HasLaw` hypothesis inside the proofs rather
than assumed publicly.
Measurability of `W` and `Z` comes from `HasLaw` and the discrete structure on `U`.
The point-mass and joint-mass bridges need no auxiliary a.e. measurability hypotheses: on a
probability space a non-measurable event has measure `0` in mathlib's convention, whereas the
right-hand sides are nonzero whenever the relevant event of `Z` has positive mass.
The source formula (8.16) is recorded as `theorem_8_3_10_jointMass_add_shift`.
Translation invariance of the uniform law under `w ↦ w + c` is the foundation primitive
`PMF.uniformOfFintype_map_addRight` in `Ch8/Theorem_8_3_10_UniformShift.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v w

@[expose] public section

namespace ProbabilityTheory

variable {G : Type v} [AddCommGroup G] [Fintype G]

section HasLaw

variable [MeasurableSpace G] [MeasurableSingletonClass G] {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type w} [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
variable {μ : Measure Ω} {W : Ω → G} {Z : Ω → U} {σ : U → G}

/-- Theorem 8.3.10 (1): for a finite abelian group `G`, a uniformly distributed `W`, a
finite-valued `Z` independent of `W`, and an arbitrary `σ : U → G`, the shifted variable
`Y := W + σ ∘ Z` is again uniformly distributed over `G`. -/
theorem theorem_8_3_10_uniform_add_shift
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) (hWZ : IndepFun W Z μ)
    (hZ : AEMeasurable Z μ) :
    HasLaw (fun ω ↦ W ω + σ (Z ω)) (PMF.uniformOfFintype G).toMeasure μ := by
      letI : IsProbabilityMeasure μ := hW.isProbabilityMeasure
      let P := fun ω => (W ω, Z ω)
      let Q := fun (a : G × U) => (a.1 + σ a.2, a.2)
      let m := (PMF.uniformOfFintype G).toMeasure
      let n := μ.map Z
      have hmP : AEMeasurable P μ := hW.aemeasurable.prodMk hZ
      have hmQ : Measurable Q := measurable_of_countable _
      have hjoint : μ.map (Q ∘ P) = m.prod n := by
        rw [← AEMeasurable.map_map_of_aemeasurable hmQ.aemeasurable hmP]
        change ((μ.map P).map Q) = _
        rw [show μ.map P = m.prod n by
          change μ.map (fun ω => (W ω, Z ω)) = m.prod n
          rw [hWZ.map_prod_eq_prod_map_map hW.aemeasurable hZ, hW.map_eq]]
        apply Measure.ext_of_singleton
        rintro ⟨t, u⟩
        rw [Measure.map_apply hmQ (measurableSet_singleton _)]
        have he : Q ⁻¹' {(t, u)} = ({t - σ u} : Set G) ×ˢ ({u} : Set U) := by
          ext x
          rcases x with ⟨a, b⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Q, Prod.mk.injEq, Set.mem_prod]
          constructor
          · rintro ⟨ha, rfl⟩
            exact ⟨eq_sub_of_add_eq ha, rfl⟩
          · rintro ⟨ha, rfl⟩
            exact ⟨add_eq_of_eq_sub ha, rfl⟩
        rw [he, ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod]
        have hunif (v : G) : m {v} = (Fintype.card G : ℝ≥0∞)⁻¹ := by
          dsimp only [m]
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
        rw [hunif, hunif]
      have hY : AEMeasurable (fun ω => W ω + σ (Z ω)) μ :=
        measurable_fst.comp_aemeasurable (hmQ.comp_aemeasurable hmP)
      refine ⟨hY, ?_⟩
      have hprob : IsProbabilityMeasure n := Measure.isProbabilityMeasure_map hZ
      change μ.map (fun ω => W ω + σ (Z ω)) = m
      rw [show (fun ω => W ω + σ (Z ω)) = Prod.fst ∘ (Q ∘ P) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          (hmQ.comp_aemeasurable hmP), hjoint, Measure.map_fst_prod, measure_univ, one_smul]

/-- Theorem 8.3.10 (2): for a finite abelian group `G`, a uniformly distributed `W`, a
finite-valued `Z` independent of `W`, and an arbitrary `σ : U → G`, the shifted variable
`Y := W + σ ∘ Z` is independent of `Z`. -/
theorem theorem_8_3_10_indepFun_add_shift
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) (hWZ : IndepFun W Z μ)
    (hZ : AEMeasurable Z μ) :
    IndepFun (fun ω ↦ W ω + σ (Z ω)) Z μ := by
      letI : IsProbabilityMeasure μ := hW.isProbabilityMeasure
      let P := fun ω => (W ω, Z ω)
      let Q := fun (a : G × U) => (a.1 + σ a.2, a.2)
      let m := (PMF.uniformOfFintype G).toMeasure
      let n := μ.map Z
      have hmP : AEMeasurable P μ := hW.aemeasurable.prodMk hZ
      have hmQ : Measurable Q := measurable_of_countable _
      have hjoint : μ.map (Q ∘ P) = m.prod n := by
        rw [← AEMeasurable.map_map_of_aemeasurable hmQ.aemeasurable hmP]
        change ((μ.map P).map Q) = _
        rw [show μ.map P = m.prod n by
          change μ.map (fun ω => (W ω, Z ω)) = m.prod n
          rw [hWZ.map_prod_eq_prod_map_map hW.aemeasurable hZ, hW.map_eq]]
        apply Measure.ext_of_singleton
        rintro ⟨t, u⟩
        rw [Measure.map_apply hmQ (measurableSet_singleton _)]
        have he : Q ⁻¹' {(t, u)} = ({t - σ u} : Set G) ×ˢ ({u} : Set U) := by
          ext x
          rcases x with ⟨a, b⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Q, Prod.mk.injEq, Set.mem_prod]
          constructor
          · rintro ⟨ha, rfl⟩
            exact ⟨eq_sub_of_add_eq ha, rfl⟩
          · rintro ⟨ha, rfl⟩
            exact ⟨add_eq_of_eq_sub ha, rfl⟩
        rw [he, ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod]
        have hunif (v : G) : m {v} = (Fintype.card G : ℝ≥0∞)⁻¹ := by
          dsimp only [m]
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
        rw [hunif, hunif]
      have hY : AEMeasurable (fun ω => W ω + σ (Z ω)) μ :=
        measurable_fst.comp_aemeasurable (hmQ.comp_aemeasurable hmP)
      have hL := theorem_8_3_10_uniform_add_shift (σ := σ) hW hWZ hZ
      apply (indepFun_iff_map_prod_eq_prod_map_map hY hZ).2
      rw [hL.map_eq]
      exact hjoint

/-- Bridge for Theorem 8.3.10 (2): for a probability sample law `μ`, the law of `(Y, Z)` is the
product of the laws of `Y` and `Z`, the joint-law reading of the independence conclusion. -/
theorem theorem_8_3_10_jointLaw_add_shift [IsProbabilityMeasure μ]
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) (hWZ : IndepFun W Z μ)
    (hZ : AEMeasurable Z μ)
    (hYZ : AEMeasurable (fun ω ↦ (W ω + σ (Z ω), Z ω)) μ) :
    (μ.map (fun ω ↦ (W ω + σ (Z ω), Z ω))) =
      (μ.map (fun ω ↦ W ω + σ (Z ω))).prod (μ.map Z) := by
        have hY := theorem_8_3_10_uniform_add_shift (σ := σ) hW hWZ hZ
        exact (theorem_8_3_10_indepFun_add_shift (σ := σ) hW hWZ hZ).map_prod_eq_prod_map_map hY.aemeasurable hZ

end HasLaw

section Mass

variable [MeasurableSpace G] [MeasurableSingletonClass G] {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type w} [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → G} {Z : Ω → U} {σ : U → G}

/-- Bridge for Theorem 8.3.10 (2), source identity (8.16): for a probability sample law `μ`, the
event `(Y = t) ∩ (Z = u)` for `Y := W + σ ∘ Z` has measure `1/|G|` times the mass of `Z = u`,
since it coincides with `(W = t - σ u) ∩ (Z = u)` and `W` is uniform. -/
theorem theorem_8_3_10_jointMass_add_shift
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) (hWZ : IndepFun W Z μ)
    (hZ : AEMeasurable Z μ)
    (t : G) (u : U) :
    μ (rvEvent (fun ω ↦ W ω + σ (Z ω)) t ∩ rvEvent Z u) =
      (Fintype.card G : ℝ≥0∞)⁻¹ * μ (rvEvent Z u) := by
        change μ ((fun ω => W ω + σ (Z ω)) ⁻¹' {t} ∩ Z ⁻¹' {u}) = _
        have he : (fun ω => W ω + σ (Z ω)) ⁻¹' {t} ∩ Z ⁻¹' {u} =
            W ⁻¹' {t - σ u} ∩ Z ⁻¹' {u} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h, hz⟩
            rw [hz] at h
            exact ⟨eq_sub_of_add_eq h, hz⟩
          · rintro ⟨h, hz⟩
            rw [show σ (Z ω) = σ u from congrArg σ hz]
            exact ⟨add_eq_of_eq_sub h, hz⟩
        rw [he, hWZ.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _)]
        rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable (measurableSet_singleton _), hW.map_eq,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
        rfl

/-- Bridge for Theorem 8.3.10 (1): for a probability sample law `μ`, every value `t : G` is
attained by the shifted variable `Y := W + σ ∘ Z` with probability `1 / |G|`, the source
identity `P[Y = t] = 1/|G|`. -/
theorem theorem_8_3_10_mass_add_shift
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) (hWZ : IndepFun W Z μ)
    (hZ : AEMeasurable Z μ) (t : G) :
    μ (rvEvent (fun ω ↦ W ω + σ (Z ω)) t) = (Fintype.card G : ℝ≥0∞)⁻¹ := by
      have hY := theorem_8_3_10_uniform_add_shift (σ := σ) hW hWZ hZ
      change μ ((fun ω => W ω + σ (Z ω)) ⁻¹' {t}) = _
      rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton _), hY.map_eq,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]

end Mass

end ProbabilityTheory
