/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.AgendaExecute
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SampledTrialBudget
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.PublicRandomBounds

@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Agenda
open ANTLocal.Computation CantorZassenhaus CompactFactor

/-- One program chooses its characteristic branch at run time and factors
every equal-degree band, including bands with a public caller scratch suffix. -/
theorem uniform_band (F : Type*) [Field F] [Fintype F] : BandChild program (bandConstant 1024) F := by
  let odd := oddMode (Fintype.card F)
  have mode := valid_odd_mode F
  apply band_of_kernel program program_sites.toAgendaSites 1024 odd mode
  intro f k _
  apply run_kernel 1024 f k
  · intro d hk active within
    exact sampled_trial_budget (F:=F) odd mode k d f.natDegree hk active within
  · intro d hk active within
    exact sampled_trial_space d f.natDegree (hk.trans active) within

end ANTLocal.Ch20.FastFactor.Agenda
end
