/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFStoreCompose
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryDynamic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCompleteSafety
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal.RandomIntRAM AntStatements.Ch15
open SEFCollection SEFCheckpoints SEFProduct
open SEFFairWord (live)

theorem program_memory {n y:ℕ} [NeZero n] (v:SourceSEFValid n y):
    StoreBound program noOracles [(n:ℤ),(y:ℤ)] storeConstant 4:=by
  let e:=SEFEntryFlags.entryCode
  let w:=n.size+1
  let t:=binaryStop w
  let input:List ℤ:=[(n:ℤ),(y:ℤ)]
  let l:=(ANTLocal.IntRAM.serialize input).length
  let M:=512*(l+SEFInputRelocation.ticks input+1)+261+(ANTLocal.IntRAM.binaryDigits n).length+(ANTLocal.IntRAM.binaryDigits y).length
  let B:=room n y
  have shape:e.length=113:=rfl
  have hn:0<n:=by have:=v.1;omega
  have width:=SEFEntrySource.width_value n hn
  have cap:flags t y w+rowCount y ≤ B:=by dsimp [B,room,t,w];omega
  obtain ⟨ref,fuel,cut,_,cf,exec,middle,front,paid,ready,counters,m0,m1,m2,m3,blank⟩:=SEFEntryDynamic.ready_timed (deterministicCode program)
    n y M B (wire e).input v.2.2.2.2.1 (by dsimp [M,l,input];omega) (by dsimp [M];omega) (by dsimp [M,l,input,B,room];omega)
    (by dsimp [B,room];omega) (by rw [width.1];dsimp [B,room];omega) (by dsimp [B,room];omega) (by simpa only [width.1] using cap)
  simp only [width.1] at ready counters m0 m1 m2 m3 blank
  let start:=live 113 ref fuel
  have cursor:Cursor e.length t n y w B 0 [] ref start:=by
    rw [shape];refine ⟨rfl,rfl,?_,counters,history_nil ..,fun _ _=>rfl⟩
    simpa only [start,live,List.length_nil,eAddr,Nat.zero_mul,Nat.add_zero] using ready
  have done:=collector_complete_safe (w:=w) e v ref ⟨m0,m1,m2,m3,blank⟩ cap width.2.1 width.2.2.1
    (by dsimp [w];have:=Nat.size_pos.mpr hn;omega) start cursor
  apply store_from_phases (M:=M) hn ref rfl (setup_bound n y) program cf _ exec front middle paid done
  intro a z h;exact segment_clock_lower program (no_external e) start a z h

theorem store:∃ C d:ℕ,0<C ∧ ∀ n y:ℕ,∀v:SourceSEFValid n y,
    StoreBound program noOracles [(n:ℤ),(y:ℤ)] C d:=by
  refine ⟨storeConstant,4,by decide,?_⟩
  intro n y v;letI : NeZero n:=⟨by have:=v.1;omega⟩
  exact program_memory v

end ANTLocal.Ch15.SEFMachine
