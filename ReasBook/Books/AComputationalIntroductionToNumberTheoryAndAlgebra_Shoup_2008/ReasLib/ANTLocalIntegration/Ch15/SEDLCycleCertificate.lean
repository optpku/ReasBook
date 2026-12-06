/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPhysicalCycle
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFAttemptSafety
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSafeAttempt
import Mathlib.Tactic

/-! A stopping-time certificate for the actual randomized collector. Every
sampled triple has its own verified exit, elapsed time, and store bound. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM (runSegment deterministicCode NoOracle)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.TwoSquaresMachine.Timing (runSegment_of_projection)
open ANTLocal.Ch15.SEDLElim (TableLayout rowBase)
open ANTLocal.Ch15.SEDLTrialMachine (stop)
open ANTLocal.SmoothRelations
open SEDLSampler SEFCheckpoints
open Classical

structure Environment {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (template : Memory) (B H w y r tab flags S s v T pp qp g a gl al pq ppGate pz : ℕ) (γ α : (ZMod p)ˣ) : Prop where
  data : Inventory (q:=q) template B H w y r tab flags S s v T pp qp g a gl al γ α
  gate_ : GateArchive template B H p q S s v pq ppGate pz
  layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B
  rowLayout : ∀i : SEDLUnits.Rows y, RowLayout B (primeBase y).card w r (rowBase tab w ((primeBase y).card+2) i)
    (flags+i.val) qp S (S+s) s s
  extern : External w H (primeBase y).card r tab qp S (S+s) s s
  sample : S+(s+(s+v))≤H
  before : H+771≤r
  headerRoom : H+770≤B
  gateQ : stop w≤pq ∧ pq+s≤S
  gateP : stop w≤ppGate ∧ ppGate+v≤S
  gateZ : stop w≤pz ∧ pz+v≤S
  fit : 2*p≤2^w
  long : v≤w

set_option maxRecDepth 8192 in
theorem uniform_attempt {P : ANTLocal.RandomIntRAM.Program} {pc done_ tm p q B H w y r tab flags S s v T pp qp g a gl al pq ppGate pz : ℕ}
    [Fact p.Prime] [Fact q.Prime] {template m : Memory} {γ α : (ZMod p)ˣ} {t : SEDLUnits.Rows y → Trial p q}
    (env : Environment (q:=q) template B H w y r tab flags S s v T pp qp g a gl al pq ppGate pz γ α) (i : SEDLUnits.Rows y)
    (st : Collecting w y H S (s+(s+v)) r tab flags i.val γ α t template m)
    (sites : CycleSites P pc done_ gammaJob alphaJob unitJob) (no : NoOracle P) (safe : StoreBound B m) :
    ∃ att : Attempt P (PMF.uniformOfFintype (Words s v)) (SEFFairWord.live pc m tm), SafeAttempt att B ∧
      ∀ x : Words s v, let good := GoodWord (q:=q) γ α y x
        let n := if good then i.val+1 else i.val
        (att.finish x).status=.running ∧ (att.finish x).core.pc=(if good ∧ i.val+1=(primeBase y).card+1 then done_ else pc) ∧
        (att.finish x).time≤tm+40000*((primeBase y).card+1)*(w+1)^3 ∧ StoreBound B (att.finish x).core.memory ∧
        Collecting w y H S (s+(s+v)) r tab flags n γ α (updated γ α t i x) template (att.finish x).core.memory := by
  classical
  have e := env.extern
  have rTab : r≤tab := by have := e.rowRaw; omega
  obtain ⟨z,prep,afterPrep⟩ := draw_gate_cycle st sites no env.layout env.gate_ e.desc env.sample env.before rTab env.headerRoom
    env.gateQ env.gateP env.gateZ safe
  obtain ⟨n,hn,pre,preSafe⟩ := prep
  obtain ⟨law,allDraw,each⟩ := afterPrep (tm+n)
  let d := 4*(s+(s+v))+1
  let get := draw (pc+20) S s v (tm+n) z
  let dest (x : Words s v) := if GoodWord (q:=q) γ α y x ∧ i.val+1=(primeBase y).card+1 then done_ else pc
  let count (x : Words s v) := if GoodWord (q:=q) γ α y x then i.val+1 else i.val
  let walkMax := (9+14*s+14*v)+(30144+6006*w+(trialSteps w (primeBase y).card gl al v s s s+(43+80*((primeBase y).card+1)*(w+1))))
  have ends (x : Words s v) : ∃ u k, k≤walkMax ∧
      ANTLocal.IntRAM.run (deterministicCode P) (get x).core k=some ⟨dest x,u⟩ ∧
      (∀a≤k,∀z',ANTLocal.IntRAM.run (deterministicCode P) (get x).core a=some z' → StoreBound B z'.memory) ∧
      StoreBound B u ∧ Collecting w y H S (s+(s+v)) r tab flags (count x) γ α (updated γ α t i x) template u := by
    obtain ⟨gate,path,one,two,three,hold⟩ := each x
    obtain ⟨u,suffix,out⟩ := word_dispatch i x hold path one two three sites env.data env.layout (env.rowLayout i)
      e env.fit env.before env.sample env.headerRoom
    have ok := boundedPath_final suffix
    obtain ⟨k,time,walk,all⟩ := suffix
    exact ⟨u,k,time,walk,all,ok,out⟩
  choose u k limits walks safeSteps ok next using ends
  let finish := fun x=>SEFFairWord.live (dest x) (u x) (tm+n+d+k x)
  have preLaw : runSegment P (SEFFairWord.live pc m tm) n=PMF.pure (SEFFairWord.live (pc+20) z (tm+n)) :=
    runSegment_of_projection P _ _ tm n pre
  have sampling : runSegment P (SEFFairWord.live pc m tm) (n+d)=(PMF.uniformOfFintype (Words s v)).map get := by
    rw [SEFProposal.segments,preLaw,PMF.pure_bind]
    exact law
  have walkLaw (x : Words s v) : runSegment P (get x) (k x)=PMF.pure (finish x) :=
    runSegment_of_projection P _ _ (tm+n+d) (k x) (walks x)
  let att : Attempt P (PMF.uniformOfFintype (Words s v)) (SEFFairWord.live pc m tm) :=
    ⟨n+d,get,k,finish,by dsimp [d]; omega,sampling,walkLaw⟩
  refine ⟨att,⟨?_,?_⟩,?_⟩
  · intro j hj state hit
    by_cases h : j≤n
    · exact SEFProposal.projection_prefix P _ _ tm n pre preSafe j h state hit
    · rw [show j=n+(j-n) by omega,SEFProposal.segments,preLaw,PMF.pure_bind] at hit
      exact allDraw (j-n) (by change j≤n+d at hj; dsimp [d] at hj; omega) state hit
  · intro x _ j hj state hit
    exact SEFProposal.projection_prefix P _ _ (tm+n+d) (k x) (walks x) (safeSteps x) j hj state hit
  · intro x
    refine ⟨rfl,rfl,?_,ok x,next x⟩
    change tm+n+d+k x≤_
    have cap := trial_steps_bound (k:=(primeBase y).card) env.data.gammaSize env.data.alphaSize env.data.wide
      env.data.short env.data.short env.data.short env.data.short env.long
    have tail := limits x
    dsimp [d,walkMax] at *
    omega

end ANTLocal.Ch15.SEDLRowPack
