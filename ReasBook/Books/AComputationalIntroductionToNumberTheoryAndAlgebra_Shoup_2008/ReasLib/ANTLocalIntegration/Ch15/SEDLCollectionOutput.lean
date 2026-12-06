/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLMatrixConstants
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLAcceptedOutput
import Mathlib.Tactic

/-! The actual final collector cursor enters a reset, reconstructs both
matrix addresses, installs q, q-1 and zero, eliminates, and halts with
the output determined by the accepted sequence. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLTrialMachine (stop)
open CRT.BitRAM (NaturalWord)
open scoped BigOperators

def finishTape (pc : ℕ) : Program := resetCode pc ++ (matrixPortsCode ++
  (ANTLocal.RandomIntRAM.deterministicCode (constInit.emit (pc+62)) ++ SEDLReadout.readout (pc+111)))

theorem collect_output_located {P : Program} {pc B w p q y pp qp S len r tab flags H : ℕ}
    [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (order : orderOf γ=q) (divides : q∣p-1) (simple : ¬q^2∣p-1)
    (member : α∈Subgroup.zpowers γ) (small : y<p) (t : SEDLUnits.Rows y → Trial p q)
    (smooth : ∀i,Smooth y (candidate γ α (t i)).val.val) (m template : Memory) (loc : Placed P pc (finishTape pc))
    (L : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B) (fit : 2*q≤2^w)
    (room : ∀c : SEDLUnits.Cols y, tab+c.val*(2*w)+((primeBase y).card+1)*(((primeBase y).card+2)*(2*w))+w≤B)
    (st : Collecting w y H S len r tab flags ((primeBase y).card+1) γ α t template m)
    (hH : stop w≤H) (before : H+514≤r) (sample : S+len≤H) (space : H+247≤B)
    (pWord : NaturalWord m pp w p) (qWord : NaturalWord m qp w q) (hp : stop w≤pp) (hq : stop w≤qp)
    (pb : pp+w≤B) (qb : qp+w≤B)
    (count : template (H+232)=((primeBase y).card:ℤ)) (stride : template (H+243)=((2*w:ℕ):ℤ))
    (width : template (H+245)=(w:ℤ)) (pPtr : template (H+247)=(pp:ℤ)) (qPtr : template (H+244)=(qp:ℤ))
    (safe : StoreBound B m) :
    let vals := fun i=> candidate γ α (t i)
    let coeff := SEDLUnits.rowCoeffs q y vals
    let U := ∑ i, coeff i*(t i).1
    let V := ∑ i, coeff i*(t i).2.1
    let out : List ℤ := if V=0 then [0] else [1,((-U/V).val:ℤ)]
    ∃ z haltPC, BoundedPath P ⟨pc,m⟩ ⟨haltPC,z⟩ (40000*((primeBase y).card+1)^3*(w+1)^3) B ∧
      pc≤haltPC ∧ P.getD haltPC .halt=.halt ∧ outputMatches z out ∧ DLAttempt γ α q out ∧ (out=[0] ↔ V=0) := by
  have one := placed_append (xs:=resetCode pc) loc
  have two := placed_append (xs:=matrixPortsCode) one.2
  have three := placed_append (xs:=ANTLocal.RandomIntRAM.deterministicCode (constInit.emit (pc+62))) two.2
  have op : Occurs P (pc+62) constInit := fun i=>three.1 i.val i.isLt
  have stored (j : ℕ) (hj : j≤247) (n1 : j≠234) (n2 : j≠239) : m (H+j)=template (H+j) :=
    st.fixed _ (by unfold FixedAddress; omega)
  obtain ⟨a,p1,heap,_,anchor,fr1⟩ := reset_run m one.1 st.anchor hH space ((stored _ (by decide) (by decide) (by decide)).trans width)
    ((stored _ (by decide) (by decide) (by decide)).trans pPtr) pWord hp pb safe
  have high (j : ℕ) : a (H+j)=m (H+j) := fr1 _ (by omega)
  obtain ⟨b,p2,ports,fr2⟩ := matrix_ports_run a two.1 anchor hH (by omega) L
    ((high 232).trans ((stored _ (by decide) (by decide) (by decide)).trans count)) ((high 234).trans st.row) ((high 239).trans st.flag)
    ((high 243).trans ((stored _ (by decide) (by decide) (by decide)).trans stride))
    ((high 244).trans ((stored _ (by decide) (by decide) (by decide)).trans qPtr))
    ((high 245).trans ((stored _ (by decide) (by decide) (by decide)).trans width)) (boundedPath_final p1)
  have highB (j : ℕ) (hj : stop w≤j) : b j=m j := (fr2 _ (by dsimp [stop] at hj; omega)).trans (fr1 _ hj)
  have qb' := qWord.transport (fun j _=>highB _ (by omega))
  have hpB : BinaryHeap (stopAt w) b := fun j hj lo=>fr2 j hj ▸ heap j hj lo
  obtain ⟨c,p3,constants,ctrl,fr3⟩ := constants_run b op ports qb' hq qb L.width hpB (boundedPath_final p2)
  have highC (j : ℕ) (hj : stopAt w≤j) : c j=m j := (fr3 _ hj).trans (highB _ hj)
  have rows := st.full
  have input : MatrixState c w tab flags 0 (initial (SEDLUnits.exponentMatrix q y (fun i=>candidate γ α (t i))))
      (fun i=>(t i).1) (fun i=>(t i).2.1) := by
    refine ⟨⟨?_,?_⟩,constants,ctrl.main,ctrl.col⟩
    · intro i j hj
      apply (rows.row i j hj).transport
      intro b hb
      have e := entry_high L i j
      exact highC _ (by omega)
    · intro i
      have lo := L.low
      have span := L.endRows
      unfold beyond at span
      exact (highC _ (by omega)).trans (rows.flag i)
  obtain ⟨z,hpc,path,above,halt,encoded,correct,failed⟩ := SEDLReadout.accepted_output_located γ α order divides simple member small t smooth c
    three.2 L fit room input (boundedPath_final p3)
  exact ⟨z,hpc,boundedPath_mono (boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans p3 path))) (by
    ring_nf; omega),by omega,halt,encoded,correct,failed⟩

theorem collect_output {P : Program} {pc B w p q y pp qp S len r tab flags H : ℕ}
    [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (order : orderOf γ=q) (divides : q∣p-1) (simple : ¬q^2∣p-1)
    (member : α∈Subgroup.zpowers γ) (small : y<p) (t : SEDLUnits.Rows y → Trial p q)
    (smooth : ∀i,Smooth y (candidate γ α (t i)).val.val) (m template : Memory) (loc : Placed P pc (finishTape pc))
    (L : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B) (fit : 2*q≤2^w)
    (room : ∀c : SEDLUnits.Cols y, tab+c.val*(2*w)+((primeBase y).card+1)*(((primeBase y).card+2)*(2*w))+w≤B)
    (st : Collecting w y H S len r tab flags ((primeBase y).card+1) γ α t template m)
    (hH : stop w≤H) (before : H+514≤r) (sample : S+len≤H) (space : H+247≤B)
    (pWord : NaturalWord m pp w p) (qWord : NaturalWord m qp w q) (hp : stop w≤pp) (hq : stop w≤qp)
    (pb : pp+w≤B) (qb : qp+w≤B)
    (count : template (H+232)=((primeBase y).card:ℤ)) (stride : template (H+243)=((2*w:ℕ):ℤ))
    (width : template (H+245)=(w:ℤ)) (pPtr : template (H+247)=(pp:ℤ)) (qPtr : template (H+244)=(qp:ℤ))
    (safe : StoreBound B m) :
    let vals := fun i=> candidate γ α (t i)
    let coeff := SEDLUnits.rowCoeffs q y vals
    let U := ∑ i, coeff i*(t i).1
    let V := ∑ i, coeff i*(t i).2.1
    let out : List ℤ := if V=0 then [0] else [1,((-U/V).val:ℤ)]
    ∃ z haltPC, BoundedPath P ⟨pc,m⟩ ⟨haltPC,z⟩ (40000*((primeBase y).card+1)^3*(w+1)^3) B ∧
      P.getD haltPC .halt=.halt ∧ outputMatches z out ∧ DLAttempt γ α q out ∧ (out=[0] ↔ V=0) := by
  obtain ⟨z,pc_,path,_above,halt,enc,valid,fail⟩ := collect_output_located γ α order divides simple member small t smooth m template loc L fit room st hH before sample space pWord qWord hp hq pb qb count stride width pPtr qPtr safe
  exact ⟨z,pc_,path,halt,enc,valid,fail⟩

end ANTLocal.Ch15.SEDLRowPack
