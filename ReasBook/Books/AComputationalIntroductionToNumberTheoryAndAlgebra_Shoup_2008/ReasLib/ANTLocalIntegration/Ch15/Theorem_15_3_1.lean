/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFProgramSpecification
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOptimalProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFStoreBound
import Mathlib.Tactic
@[expose] public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AntStatements.Ch15

/-- Integer rounding of the source smoothness choice changes no leading asymptotic constant. -/
def sourceSEFOptimalY (n : ℕ) : ℕ :=
  max 2 ⌊Real.exp ((1 / Real.sqrt 2) * Real.sqrt (Real.log n * Real.log (Real.log n)))⌋₊

/-- Genuine finite SEF code, actual expected execution time and actual failure probability. -/
theorem sef_optimal_subexponential_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, 0 < C ∧
      ∃ error : ℕ → ℝ, Tendsto error atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ hvalid : SourceSEFValid n (sourceSEFOptimalY n),
        letI : NeZero n := ⟨by have hn : 1 < n := hvalid.1; omega⟩
        SourceSEFMachineLaw program n (sourceSEFOptimalY n) hvalid ∧
        ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ),(sourceSEFOptimalY n : ℤ)]
          (sourceSEFValidOutput n)
          (ENNReal.ofReal (Real.exp ((2 * Real.sqrt 2 + error n) *
            Real.sqrt (Real.log n * Real.log (Real.log n))))) C d ∧
        ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
          [(n : ℤ),(sourceSEFOptimalY n : ℤ)] (fun out => out = [-1]) ≤ 1 / 2 := by
  obtain ⟨C,d,hC,memory⟩:=ANTLocal.Ch15.SEFMachine.store
  have cutoff:sourceSEFOptimalY =ᶠ[atTop] ANTLocal.SEDL.smoothnessChoice:=by
    filter_upwards [ANTLocal.Ch15.RoundedSmoothness.cutoff_eventually_ge_two] with n hn
    exact max_eq_right hn
  obtain ⟨err,cv,rest⟩:=ANTLocal.Ch15.SEFMachine.specialize sourceSEFOptimalY cutoff
  refine ⟨ANTLocal.Ch15.SEFMachine.program,C,d,hC,err,cv,?_⟩
  filter_upwards [rest] with n spec v
  letI : NeZero n:=⟨by have:=v.1;omega⟩
  obtain ⟨law,ticks,fail⟩:=spec v
  exact ⟨law,⟨law.1,law.2.1,ticks,memory n (sourceSEFOptimalY n) v⟩,fail⟩

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 15.













-/
