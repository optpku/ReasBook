/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_8_5_ProductLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Theorem 8.8.5: statistical distance of independent tuples

This is Theorem 8.34 in the book. Let `X₁, …, Xₙ, Y₁, …, Yₙ` be random variables on a finite sample
space `Ω` with law `P`, where `{Xᵢ}` is mutually independent and `{Yᵢ}` is mutually independent.
Then `Δ[(X₁, …, Xₙ); (Y₁, …, Yₙ)] ≤ ∑ i, Δ[Xᵢ; Yᵢ]`. No independence between the two families,
and no relation between `Xᵢ` and `Yᵢ`, is required.

The tuple statistics live in `PMF.StatisticalDistance` (`tupleLaw`), and the reusable law-level
engine is `PMF.StatisticalDistance.pi_law_statisticalDistance_le_sum`. The finite sample space has all singleton sets measurable, as in the printed discrete model.
Thus all random variables on it are measurable, and their tuple laws are determined by point masses.
-/

open MeasureTheory ProbabilityTheory ENNReal

@[expose] public section

universe u v

namespace ProbabilityTheory

namespace PMF

namespace StatisticalDistance

variable {n : ℕ} {Ω : Type u} {S : Fin n → Type v}

/-- Theorem 8.8.5 (book Theorem 8.34): let `{X i}` and `{Y i}` be random variables on a finite
sample space `Ω` with law `P`, taking values in finite sets `S i`, with `{X i}` mutually independent
(`hX`) and `{Y i}` mutually independent (`hY`) under `P`. Then the statistical distance
`Δ[(X₁, …, Xₙ); (Y₁, …, Yₙ)]` of the tuple laws `tupleLaw P X` and `tupleLaw P Y` is at most
`∑ i, Δ[Xᵢ; Yᵢ]`, the sum of the coordinate statistical distances of the laws `P.map (X i)` and
`P.map (Y i)`. The two families need not be independent of each other. -/
theorem tupleLaw_statisticalDistance_le_sum [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : PMF Ω) [IsProbabilityMeasure P.toMeasure]
    (X Y : ∀ i : Fin n, Ω → S i) [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)] [∀ i, Fintype (S i)]
    (hX : iIndepFun X P.toMeasure) (hY : iIndepFun Y P.toMeasure) :
    (tupleLaw P X).statisticalDistance (tupleLaw P Y) ≤
      ∑ i, (P.map (X i)).statisticalDistance (P.map (Y i)) := by
  classical
  have hmass {T : Type v} [MeasurableSpace T] [MeasurableSingletonClass T]
      (f : Ω → T) (t : T) :
      P.map f t = P.toMeasure (f ⁻¹' {t}) := by
    have hf := measurable_of_finite f
    rw [← PMF.toMeasure_apply_singleton (P.map f) t (measurableSet_singleton t),
      ← PMF.toMeasure_map f P hf, Measure.map_apply hf (measurableSet_singleton t)]
  have htuple (W : ∀ i : Fin n, Ω → S i) (hW : iIndepFun W P.toMeasure) :
      tupleLaw P W = productLaw (fun i ↦ P.map (W i))
        (tupleLaw_productLaw_normalization _) := by
    apply PMF.ext
    intro t
    rw [tupleLaw_def, productLaw_apply, hmass]
    simp_rw [hmass]
    have hSet : (fun (ω : Ω) (i : Fin n) ↦ W i ω) ⁻¹' {t} =
        ⋂ i ∈ Finset.univ, W i ⁻¹' {t i} := by
      ext ω
      simp [funext_iff]
    rw [hSet]
    exact hW.measure_inter_preimage_eq_mul Finset.univ
      (fun i _ ↦ measurableSet_singleton (t i))
  rw [htuple X hX, htuple Y hY]
  exact pi_law_statisticalDistance_le_sum _ _ _ _

/-- Theorem 8.8.5 in the `Δ[X; Y]` vocabulary of Definition 8.8.2: for random variables on a finite
sample space under `P`, with `{X i}` and `{Y i}` each mutually independent,
`Δ[(X₁, …, Xₙ); (Y₁, …, Yₙ)] ≤ ∑ i, Δ[Xᵢ; Yᵢ]`, where the outer distance is
`PMF.statisticalDistance` of the tuple laws `P.map (fun ω i ↦ X i ω)` and
`P.map (fun ω i ↦ Y i ω)`, and the inner distances are
`PMF.statisticalDistance (P.map (X i)) (P.map (Y i))`, which is
`P.statisticalDistanceOfRandomVariables (X i) (Y i)` by Definition 8.8.2. -/
theorem statisticalDistanceOfRandomVariables_familyTuple_le_sum [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : PMF Ω) [IsProbabilityMeasure P.toMeasure]
    (X Y : ∀ i : Fin n, Ω → S i) [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)] [∀ i, Fintype (S i)]
    (hX : iIndepFun X P.toMeasure) (hY : iIndepFun Y P.toMeasure) :
    (P.map fun ω i ↦ X i ω).statisticalDistance (P.map fun ω i ↦ Y i ω) ≤
      ∑ i, (P.map (X i)).statisticalDistance (P.map (Y i)) := by
  simpa only [tupleLaw_def] using tupleLaw_statisticalDistance_le_sum P X Y hX hY

end StatisticalDistance

end PMF

end ProbabilityTheory
