/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLDrawCycle
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTrialInventory
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLWordAcceptance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLStageCost
import Mathlib.Tactic

/-! Pointwise outcomes for every uniformly sampled raw triple in an actual
collector cycle. The finite success event is precisely GoodWord. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM (Memory)
open AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLElim (TableLayout rowBase)
open ANTLocal.Ch15.SEDLTrialMachine (stop)
open ANTLocal.SmoothRelations
open ANTLocal.RandomIntRAM (deterministicCode)
open SEDLSampler
open Classical

def updated {p q y s v : ℕ} [Fact p.Prime] (γ α : (ZMod p)ˣ) (t : SEDLUnits.Rows y → Trial p q)
    (i : SEDLUnits.Rows y) (x : Words s v) : SEDLUnits.Rows y → Trial p q :=
  if hx : GoodWord (q:=q) γ α y x then Function.update t i (decodeRange ⟨x,hx.choose⟩) else t

set_option maxRecDepth 8192 in
theorem word_dispatch {P : ANTLocal.RandomIntRAM.Program} {pc done_ p q w y H S s v r tab flags B T pp qp g a gl al : ℕ}
    [Fact p.Prime] [Fact q.Prime] {γ α : (ZMod p)ˣ} {t : SEDLUnits.Rows y → Trial p q} (i : SEDLUnits.Rows y)
    {template gateMem drawMem : Memory} (x : Words s v)
    (ready : Collecting w y H S (s+(s+v)) r tab flags i.val γ α t template gateMem)
    (gate : BoundedPath (deterministicCode P) ⟨pc+24,drawMem⟩ ⟨if InRange p q x then pc+57 else pc,gateMem⟩ (9+14*s+14*v) B)
    (uWord : CRT.BitRAM.NaturalWord gateMem S s x.1.val) (vWord : CRT.BitRAM.NaturalWord gateMem (S+s) s x.2.1.val)
    (hWord : CRT.BitRAM.NaturalWord gateMem (S+s+s) v x.2.2.val)
    (sites : CycleSites P pc done_ gammaJob alphaJob unitJob)
    (stock : Inventory (q:=q) template B H w y r tab flags S s v T pp qp g a gl al γ α)
    (layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B)
    (L : RowLayout B (primeBase y).card w r (rowBase tab w ((primeBase y).card+2) i) (flags+i.val) qp S (S+s) s s)
    (E : External w H (primeBase y).card r tab qp S (S+s) s s)
    (fit : 2*p≤2^w) (before : H+771≤r) (sample : S+(s+(s+v))≤H) (room : H+770≤B) :
    let k := (primeBase y).card
    let good := GoodWord (q:=q) γ α y x
    let next := if good then i.val+1 else i.val
    let addr := if good ∧ i.val+1=k+1 then done_ else pc
    ∃ z, BoundedPath (deterministicCode P) ⟨pc+24,drawMem⟩ ⟨addr,z⟩
      ((9+14*s+14*v)+(30144+6006*w+(trialSteps w k gl al v s s s+(43+80*(k+1)*(w+1))))) B ∧
      Collecting w y H S (s+(s+v)) r tab flags next γ α (updated γ α t i x) template z := by
  dsimp only
  by_cases valid : InRange p q x
  · let tx := decodeRange (p:=p) (q:=q) ⟨x,valid⟩
    let t' := Function.update t i tx
    have current : t' i=tx := Function.update_self ..
    have old (j : SEDLUnits.Rows y) (hj : j.val < i.val) : t' j=t j :=
      Function.update_of_ne (by intro eq; subst j; omega) _ _
    have uEq : (t' i).1.val=x.1.val := by rw [current]; exact ZMod.val_natCast_of_lt valid.1
    have vEq : (t' i).2.1.val=x.2.1.val := by rw [current]; exact ZMod.val_natCast_of_lt valid.2.1
    have aEq : (t' i).2.2.val.val=x.2.2.val := by rw [current]; exact ZMod.val_natCast_of_lt valid.2.2.2
    have changed := ready.relabel old
    obtain ⟨cold,archive⟩ := materialize stock changed sample before room E.first.1 (uEq.symm ▸ uWord)
      (vEq.symm ▸ vWord) (aEq.symm ▸ hWord)
    rw [if_pos valid] at gate
    have step := collect_step γ α t' i gammaJob alphaJob unitJob gateMem template sites.stage_ cold fit layout L E archive
      (by omega) (by omega) sample stock.endFlag changed (boundedPath_final gate)
    dsimp only at step
    by_cases smooth : Smooth y (candidate γ α (t' i)).val.val
    · have good : GoodWord (q:=q) γ α y x := ⟨valid,by simpa only [current] using smooth⟩
      have eq : updated γ α t i x=t' := by simp only [updated,dif_pos good]; rfl
      rw [if_pos smooth] at step
      obtain ⟨z,path,inc⟩ := step
      simp only [good,true_and,if_true,eq]
      exact ⟨z,boundedPath_trans gate path,inc⟩
    · have bad : ¬GoodWord (q:=q) γ α y x := fun h => smooth (by rw [current]; exact h.choose_spec)
      rw [if_neg smooth] at step
      obtain ⟨z,path,same⟩ := step
      simp only [bad,false_and,if_false,updated]
      exact ⟨z,boundedPath_mono (boundedPath_trans gate path) (by omega),same.relabel fun j hj=>(old j hj).symm⟩
  · have bad : ¬GoodWord (q:=q) γ α y x := fun h=>valid h.choose
    rw [if_neg valid] at gate
    simp only [bad,false_and,if_false,updated]
    exact ⟨gateMem,boundedPath_mono gate (by omega),ready⟩

end ANTLocal.Ch15.SEDLRowPack
