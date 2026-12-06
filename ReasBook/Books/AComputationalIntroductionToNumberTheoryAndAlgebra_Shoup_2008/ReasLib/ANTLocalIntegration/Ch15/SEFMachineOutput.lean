/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFMachineHalt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCanonicalResult
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryFlags
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal SEFCollection SEFCheckpoints SEFProduct
open ANTLocal.RandomIntRAM
open AntStatements.Ch15
open scoped ENNReal
attribute [local instance] Classical.propDecidable

theorem result_at_entry (entry:IntRAM.Program) {t n y w B:ℕ} [NeZero n] (valid:SourceSEFValid n y)
    (ref:IntRAM.Memory) (ports:Pointers t y w ref) (cap:flags t y w+rowCount y ≤ B)
    (hw:0<w) (space:2*n ≤ 2^w) (size:n.size+2 ≤ 2*w) (s:State) (ctx:Cursor entry.length t n y w B 0 [] ref s)
    (spec:List ℤ→Prop):potential (executable entry) (outputWeight spec) s=mean (sourceSEFOutputLaw n y valid) (fun a=>if spec [a] then 1 else 0):=by
  let P:=executable entry
  let env:Inputs P entry.length t n y w B:=⟨(wire entry).collect,(wire entry).no,by have:=valid.1;omega,hw,space,cap⟩
  apply output_observable valid env (outputWeight spec) (output_progress P spec) (fun st active=>by simp [outputWeight,active]) _ _ s ctx
  intro d H full good z done
  obtain ⟨stop,⟨fuel,_,run,_⟩,halt,out⟩:=halt_after entry valid ref ports cap hw space size H full good z done
  rw [terminal_cost done.1.active run halt (output_progress P spec),final_weight _ out spec]

def program:=executable SEFEntryFlags.entryCode
def room (n y:ℕ):ℕ:=
  let w:=n.size+1
  let l:=(IntRAM.serialize [(n:ℤ),(y:ℤ)]).length
  512*(l+SEFInputRelocation.ticks [(n:ℤ),(y:ℤ)]+1)+(261+(IntRAM.binaryDigits n).length+(IntRAM.binaryDigits y).length)+
    (binaryStop w+y)+2*y+(flags (binaryStop w) y w+rowCount y)
theorem prefix_ready {n y:ℕ} [NeZero n] (hv:SourceSEFValid n y):
    let w:=n.size+1;let t:=binaryStop w;let B:=room n y
    ∃fuel≤SEFEntryFlags.cost n y,∃ref,
      runSegment program (initial [(n:ℤ),(y:ℤ)]) fuel=PMF.pure (SEFFairWord.live 113 ref fuel) ∧
      Cursor 113 t n y w B 0 [] ref (SEFFairWord.live 113 ref fuel) ∧ Pointers t y w ref ∧ flags t y w+rowCount y ≤ B:=by
  dsimp only
  have width:=(SEFEntrySource.width_value n (by have:=hv.1;omega)).1
  have ro:flags (binaryStop (n.size+1)) y (n.size+1)+rowCount y ≤ room n y:=by dsimp [room];omega
  obtain ⟨u,⟨k,cost,path,_⟩,ready,counters,m0,m1,m2,m3,blank⟩:=SEFEntryFlags.ready (deterministicCode program) n y (room n y)
    (wire SEFEntryFlags.entryCode).input hv.2.2.2.2.1 (by dsimp [room];omega) (by dsimp [room];omega)
    (by dsimp [room];rw [width];omega) (by dsimp [room];omega) (by simpa only [width] using ro)
  simp only [width] at ready counters m0 m1 m2 m3 blank
  refine ⟨k,cost,u,?_,⟨rfl,rfl,?_,counters,history_nil ..,fun _ _=>rfl⟩,⟨m0,m1,m2,m3,blank⟩,ro⟩
  · exact (by simpa [SEFFairWord.live,initial] using ANT.Ch4.TwoSquaresMachine.Timing.runSegment_of_projection program _ _ 0 k path)
  · simpa only [SEFFairWord.live,List.length_nil,eAddr,Nat.zero_mul,Nat.add_zero] using ready

theorem outcome {n y:ℕ} [NeZero n] (hv:SourceSEFValid n y) (spec:List ℤ→Prop):
    outcomeProbability program noOracles [(n:ℤ),(y:ℤ)] spec=mean (sourceSEFOutputLaw n y hv) (fun z=>if spec [z] then 1 else 0):=by
  obtain ⟨k,_,ref,path,ctx,ports,cap⟩:=prefix_ready hv
  have info:=SEFEntrySource.width_value n (by have:=hv.1;omega)
  have shape:SEFEntryFlags.entryCode.length=113:=rfl
  rw [←outcome_from_input program _ spec,roll program (output_progress program spec) _ k,path,mean_pure]
  exact result_at_entry SEFEntryFlags.entryCode hv ref ports cap info.2.1 info.2.2.1 (by have:=hv.1;have:=Nat.size_pos.mpr (show 0<n by omega);omega) _ (by simpa only [shape] using ctx) spec
end ANTLocal.Ch15.SEFMachine
