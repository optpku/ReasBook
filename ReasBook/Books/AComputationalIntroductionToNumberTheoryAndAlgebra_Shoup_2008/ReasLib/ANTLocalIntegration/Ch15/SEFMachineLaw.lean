/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFMachineOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.Lemma_15_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFProgramSpecification
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open AntStatements.Ch15 ANTLocal.RandomIntRAM SEFCheckpoints
open scoped ENNReal
attribute [local instance] Classical.propDecidable

theorem point {n y:ℕ} [NeZero n] (v:SourceSEFValid n y) (a:ℤ):
    outcomeProbability program noOracles [(n:ℤ),(y:ℤ)] (fun out=>out=[a])=sourceSEFOutputLaw n y v a:=by
  rw [outcome v]
  simp [mean,mul_ite,tsum_ite_eq']

theorem valid {n y:ℕ} [NeZero n] (v:SourceSEFValid n y):
    outcomeProbability program noOracles [(n:ℤ),(y:ℤ)] (sourceSEFValidOutput n)=1:=by
  rw [outcome v,←mean_const (sourceSEFOutputLaw n y v) 1]
  apply tsum_congr
  intro z
  by_cases h:z∈(sourceSEFOutputLaw n y v).support
  · have pass:sourceSEFValidOutput n [z]:=by
      rcases (sef_exact_failure_probability n y v).2.2 z h with rfl|⟨d,rfl,lo,hi,dvd⟩
      · exact .inl rfl
      · exact .inr ⟨d,lo,hi,dvd,rfl⟩
    simp [pass,mean_const]
  · have hz:sourceSEFOutputLaw n y v z=0:=by simpa [PMF.mem_support_iff] using h
    simp [hz]

theorem machine_law {n y:ℕ} [NeZero n] (v:SourceSEFValid n y):
    SourceSEFMachineLaw program n y v ∧
    outcomeProbability program noOracles [(n:ℤ),(y:ℤ)] (fun out=>out=[-1]) ≤ 1/2:=by
  exact ⟨⟨no_external _,valid v,point v⟩,(point v (-1)).le.trans (sef_exact_failure_probability n y v).2.1⟩

end ANTLocal.Ch15.SEFMachine
