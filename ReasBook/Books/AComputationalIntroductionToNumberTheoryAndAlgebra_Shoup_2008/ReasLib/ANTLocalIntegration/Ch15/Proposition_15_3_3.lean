/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFProgramSpecification
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch15

/-- This comparison uses the uniform unit law, not the random-square law. -/
theorem sef_sigma_interval_comparison (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y) :
    (sourceSEFSmoothUnits n y).card = sourceSEFSmoothCount y (n-1) ∧
    sourceSEFSmoothCount y (n-1) = sourceSEFSmoothCount y n ∧
    sourceSEFFraction (sourceSEFSmoothUnits n y) =
      (sourceSEFSmoothCount y n : ℝ) / n.totient ∧
    (sourceSEFSmoothCount y n : ℝ) / n ≤ sourceSEFFraction (sourceSEFSmoothUnits n y) := by sorry

/-- Equivalent logarithmic form of the source regime y=exp((log n)^(lambda+o(1))). -/
def SourceSEFSubexponentialParameter (y : ℕ → ℕ) (lambda : ℝ) : Prop :=
  (∀ᶠ n : ℕ in atTop, 2 ≤ y n) ∧
    Tendsto (fun n : ℕ => Real.log (Real.log (y n)) / Real.log (Real.log n)) atTop (nhds lambda)

/-- The complete missing tail of the canonical JSON is formula(15.8) in the original source. -/
theorem sef_general_subexponential_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, 0 < C ∧
      ∀ (y : ℕ → ℕ) (lambda : ℝ), 0 < lambda → lambda < 1 →
      SourceSEFSubexponentialParameter y lambda →
      ∃ error : ℕ → ℝ, Tendsto error atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ hvalid : SourceSEFValid n (y n),
        letI : NeZero n := ⟨by have hn : 1 < n := hvalid.1; omega⟩
        SourceSEFMachineLaw program n (y n) hvalid ∧
        ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ),(y n : ℤ)] (sourceSEFValidOutput n)
          (ENNReal.ofReal (Real.exp ((1 + error n) *
            max ((Real.log n / Real.log (y n)) * Real.log (Real.log n) + 2 * Real.log (y n))
              (3 * Real.log (y n))))) C d := by sorry

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 15.




-/


namespace Ch15
/-- The exponent in the general Algorithm SEF bound, equation (15.8). -/
noncomputable def sefRunningTimeBoundMaxY (n y : ℝ) : ℝ :=
  max ((Real.log n / Real.log y) * Real.log (Real.log n) + 2 * Real.log y) (3 * Real.log y)
end Ch15
