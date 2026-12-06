/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFMachineOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPairCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFExecutionCost
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal.RandomIntRAM AntStatements.Ch15
open SEFProduct SEFCollection SEFCheckpoints
open ANTLocal.SmoothRelations
open scoped ENNReal

theorem physical_time {n y:ℕ} [NeZero n] (v:SourceSEFValid n y):
    let w:=n.size+1
    expectedTime program noOracles [(n:ℤ),(y:ℤ)] ≤
      (SEFEntryFlags.cost n y:ℝ≥0∞)+
      (5000*(w+1)^2*(y+1)^2:ℕ)*(2^w:ℝ≥0∞)*(2^w:ℝ≥0∞)/(n.totient*smoothCount (n-1) y:ℕ)+
      (100000*(w+1)^3*(y+1)^3:ℕ):=by
  dsimp only
  let w:=n.size+1
  let t:=binaryStop w
  let B:=room n y
  let e:=SEFEntryFlags.entryCode
  have shape:e.length=113:=rfl
  let P:=executable e
  let F:ℕ:=100000*(w+1)^3*(y+1)^3
  have hn:0<n:=by have:=v.1;omega
  have width:=SEFEntrySource.width_value n hn
  have cap2:n ≤ 2^w:=by have:=width.2.2.1;dsimp [w];omega
  obtain ⟨k,kle,ref,start,ctx,ports,cap⟩:=prefix_ready v
  let env:Inputs P e.length t n y w B:=⟨(wire e).collect,(wire e).no,hn,width.2.1,width.2.2.1,cap⟩
  letI : Fintype (firstGood w n y):=Fintype.ofFinite _
  have whole:=collector_time v env (ref:=ref) (F:ℝ≥0∞) (by
    intro d H full good z hz
    obtain ⟨stop,⟨fuel,fc,run,_⟩,halt,out⟩:=halt_after (w:=w) e v ref ports cap width.2.1 width.2.2.1
      (by dsimp [w];have:=Nat.size_pos.mpr hn;omega) H full good z hz
    rw [terminal_cost hz.1.active run halt (clock_progress P env.no)]
    have bound:=endpoint_ticks v w cap2 (natUnit n d) (recovered y H)
    dsimp only [clockValue];exact_mod_cast (show z.time+fuel+1 ≤ z.time+F by dsimp [F];omega))
    _ (by simpa only [shape] using ctx)
  rw [first_card v cap2] at whole
  rw [← time_from_input,roll program (clock_progress program env.no) _ k,start,mean_pure]
  apply whole.trans
  have kc:(clockValue (SEFFairWord.live 113 ref k)) ≤ (SEFEntryFlags.cost n y:ℝ≥0∞):=by
    dsimp [clockValue,SEFFairWord.live];exact_mod_cast kle
  have ph:(phaseCost true w y:ℝ≥0∞)+((rowCount y-1:ℕ):ℝ≥0∞)*(phaseCost false w y:ℝ≥0∞) ≤
      ((5000*(w+1)^2*(y+1)^2:ℕ):ℝ≥0∞):=by exact_mod_cast attempt_ticks w y
  gcongr
end ANTLocal.Ch15.SEFMachine
