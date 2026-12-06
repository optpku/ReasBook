/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFProgramSpecification
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
attribute [local instance] Classical.propDecidable

/-- The complete source stage-one law is realized by an actual finite random program. -/
theorem sef_stage_one_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y),
      let k := (sourceSEFFactorBase y).card
      let A := sourceSEFSmoothUnits n y
      let law := sourceSEFRelationsLaw (k+2) A (by sorry)
      ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ),(y : ℤ)]
        (fun out => ∃ o : SourceSEFTrace n y (k+2), out = sourceSEFTraceEncoding o)
        (ENNReal.ofReal (K * (sourceSEFFraction A)⁻¹ * k^2 * (n.size+1)^e)) C d ∧
      ∀ o : SourceSEFTrace n y (k+2),
        ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
          [(n : ℤ),(y : ℤ)] (fun out => out = sourceSEFTraceEncoding o) = law o := by sorry

/-- Stage two's Gaussian elimination is an actual bounded computation on source-sized rows. -/
theorem sef_stage_two_actual_gaussian_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (n k : ℕ), 1 < n → 0 < k → ∀ rows : Fin (k+2) → Fin (k+1) → ℤ,
      (∀ i j, (rows i j).natAbs ≤ n.size+1) →
      ∃ c : Fin (k+2) → Bool,
        (∃ i, c i = true) ∧ (∀ j, Even (∑ i, if c i then rows i j else 0)) ∧
        ANTLocal.IntRAM.ComputesWithin program
          ((k : ℤ) :: (List.ofFn (fun i => List.ofFn (rows i))).flatten)
          ((List.ofFn c).map (fun b => if b then 1 else 0))
          (K * k^3 * (n.size+1)^e) C d := by sorry

/-- The real full program has E[Z] <= (sigma^-1 k^2+k^3)len(n)^O(1), with the exact SEF output law. -/
theorem sef_total_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y),
      let k := (sourceSEFFactorBase y).card
      let σ := sourceSEFFraction (sourceSEFSmoothUnits n y)
      SourceSEFMachineLaw program n y hvalid ∧
      ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ),(y : ℤ)] (sourceSEFValidOutput n)
        (ENNReal.ofReal (K * (σ⁻¹ * k^2 + k^3) * (n.size+1)^e)) C d := by sorry

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 15.





-/
