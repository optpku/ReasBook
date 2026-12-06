/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorSafety
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFMachineHalt
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal
open ANTLocal.RandomIntRAM
open AntStatements.Ch15
open SEFCheckpoints SEFProduct SEFCollection SEFProposal
open ANT.Ch4.AdaptiveDivision.StoreSafety (StoreBound)
open ANT.Ch4.AdaptiveDivision.StoreSafety (BoundedPath)
open ANT.Ch4.TwoSquaresMachine.Timing (runSegment_of_projection)

private theorem halted_tail (P:Program) (z:IntRAM.State) (tm:ℕ)
    (halt:P.getD z.pc (.deterministic .halt)=.deterministic .halt) (k:ℕ):
    runSegment P ⟨z,.running,tm⟩ (k+1)=PMF.pure ⟨z,.done,tm+1⟩:=by
  induction k with
  | zero=>simp only[runSegment,PMF.pure_bind,step,ne_eq,not_true_eq_false,if_false,halt]
  | succ k ih=>rw[runSegment,ih,PMF.pure_bind];simp[step]

theorem path_forever_safe (P:Program) (s:State) (z:IntRAM.State) (T B:ℕ)
    (active:s.status=.running) (path:BoundedPath (deterministicCode P) s.core z T B)
    (halt:P.getD z.pc (.deterministic .halt)=.deterministic .halt):ForeverSafe P B s:=by
  obtain ⟨t,_,exec,bounded⟩:=path
  have live:s=⟨s.core,.running,s.time⟩:=by cases s;cases active;rfl
  have full:runSegment P s t=PMF.pure ⟨z,.running,s.time+t⟩:=by
    conv_lhs=>rw[live]
    exact runSegment_of_projection P _ _ s.time t exec
  intro fuel u hu
  by_cases early:fuel≤t
  · exact projection_prefix P _ _ s.time t exec bounded fuel early u (by rwa[←live])
  · rw[show fuel=t+((fuel-t-1)+1) by omega,segments,full,PMF.pure_bind,halted_tail P z _ halt,
      PMF.mem_support_pure_iff]at hu
    subst u;exact bounded t le_rfl z exec

theorem collector_complete_safe (entry:IntRAM.Program) {t n y w B:ℕ} [NeZero n] (valid:SourceSEFValid n y)
    (ref:IntRAM.Memory) (ports:Pointers t y w ref) (cap:flags t y w+rowCount y≤B)
    (hw:0<w) (space:2*n≤2^w) (size:n.size+2≤2*w) (s:State)
    (ctx:Cursor entry.length t n y w B 0 [] ref s):ForeverSafe (executable entry) B s:=by
  let env:Inputs (executable entry) entry.length t n y w B:=
    ⟨(wire entry).collect,(wire entry).no,by have:=valid.1;omega,hw,space,cap⟩
  apply collector_forever_safe env _ s ctx
  intro d H full good start hs
  obtain ⟨z,path,halt,_⟩:=halt_after entry valid ref ports cap hw space size H full good start hs
  exact path_forever_safe (executable entry) start z _ B hs.1.active path halt

private theorem next_clock (P:Program) (b:Fin 2) (s:State):s.time≤(SEFFairWord.next P b s).time:=by
  unfold SEFFairWord.next
  split
  · exact le_rfl
  · split
    · simp
    · split <;>simp[fault]
    · split <;>simp[fault]
    · simp[fault]

theorem segment_clock_lower (P:Program) (no:NoOracle P) (s:State):
    ∀t,∀z∈(runSegment P s t).support,s.time≤z.time:=by
  intro t;induction t with
  | zero=>intro z hz;simp only[runSegment,PMF.mem_support_pure_iff]at hz;subst z;exact le_rfl
  | succ t ih=>
    intro z hz
    rw[runSegment]at hz
    obtain ⟨u,hu,huz⟩:=(PMF.mem_support_bind_iff ..).mp hz
    rw[SEFFairWord.one_step P no]at huz
    obtain ⟨b,_,rfl⟩:=(PMF.mem_support_map_iff ..).mp huz
    exact (ih u hu).trans (next_clock P b u)
end ANTLocal.Ch15.SEFMachine
end
