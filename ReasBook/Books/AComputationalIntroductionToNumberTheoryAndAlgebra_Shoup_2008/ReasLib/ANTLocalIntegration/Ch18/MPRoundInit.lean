/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPProjectionFilter
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Rounds
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.EqualDegreeOutput
open ANTLocal.Ch19 ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RIP
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F] [Fintype F]

def initPortsCode : Program := controlCode highPorts ++ deterministic [.fieldConst 165 1,.jump 64]

/-- Prepare all persistent ports and initialize the source's current monic
accumulator to one, while keeping the archived input. -/
theorem init_ready (P : Program) (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (dm : dimensions ell M) (lb : Placed P 0 bootCode) (lh : Placed P 31 initPortsCode) :
    ∃ n y, DetPath P (FieldRAM.initial (bookInput ell M seq)) y n ∧
      y.pc=64 ∧ y.status=.running ∧ env y ell M ∧ y.naturals 159=0 ∧
      matrixSaved y ell M seq ∧ polySaved y ell M (1:F[X]) ∧
      y.fieldOps=0 ∧ y.fieldSpace≤capacity ell M := by
  obtain ⟨n,s,boots,pc,live,regs,deg,mat,cost,room⟩:=boot_run P ell M seq lb
  let t:=controlState highPorts s
  let u:=FieldRAM.nextField t (polyAddr ell M) (1:F) [] 0
  let y:={u with pc:=64}
  obtain ⟨lc,lp⟩:=placed_append lh
  have init:=control_run P 31 highPorts s lc pc live
  obtain ⟨envt,degt⟩:=install_ports s regs
  obtain ⟨post,l,f,c,sp⟩:=controlledState_frame highPorts s
  have tpc : t.pc=48 := post.trans (by rw [pc]; rfl)
  have tlive : t.status=.running := l.trans live
  have f1 : P[t.pc]?=some (det (.fieldConst 165 1)) := by rw [tpc]; exact lp 0 (by decide)
  have p1 : DetPath P t u 1 := DetPath.one f1 (by
    rw [FieldRAM.step,if_neg (not_not_intro tlive),det_fetch f1]; dsimp; rw [envt.accumulator]; simp [u])
  have upc : u.pc=49 := by change t.pc+1=49; rw [tpc]
  have ulive : u.status=.running:=tlive
  have f2 : P[u.pc]?=some (det (.jump 64)) := by rw [upc]; exact lp 1 (by decide)
  have p2 : DetPath P u y 1 := DetPath.one f2 (by
    rw [FieldRAM.step,if_neg (not_not_intro ulive),det_fetch f2])
  have Spos:=dm.size
  refine ⟨_,y,boots.trans (init.trans (p1.trans p2)),rfl,ulive,?_,?_,?_,?_,?_,?_⟩
  · exact envt.frame (fun _ _ _ _ _ ↦ rfl)
  · exact degt.trans deg
  · intro i hi j
    have mb:=matrix_window hi j.isLt
    have ne : matrixAddr ell M+2*(i*ell+j.val)≠polyAddr ell M := by unfold polyAddr; omega
    change Function.update t.fields (polyAddr ell M) 1 (matrixAddr ell M+2*(i*ell+j.val))=_
    rw [Function.update_of_ne ne,show t.fields=s.fields from f,mat i hi j]
  · intro i hi
    simp only [natDegree_one,Nat.le_zero] at hi
    subst i
    change Function.update t.fields (polyAddr ell M) 1 (polyAddr ell M+2*0)=_
    simp
  · exact c.trans cost
  · change max t.fieldSpace (max (polyAddr ell M+1) 0)≤capacity ell M
    have := sp.trans_le room
    simpa [polyAddr,capacity] using (show max t.fieldSpace (max (4*span ell M+1+1) 0)≤24*span ell M by
      change t.fieldSpace≤24*span ell M at this; omega)

def drawHead : List NatCommand := [.add 61 171 193,.constant 62 0,.add 60 61 151]
def sampleCode : Program := controlCode drawHead ++ drawWindowCode 67 80
def sampled {ell : ℕ} (M : ℕ) (s : State F) (v : Fin ell → F) : State F :=
  drawnWindow (controlState drawHead s) 67 80 (9*span ell M) v

theorem sample_law (P : Program) (ell M : ℕ) (s : State F) (d : ℕ)
    (loc : Placed P 64 sampleCode) (pc : s.pc=64) (live : s.status=.running) (r : env s ell M) :
    advance P (3+(4*ell+3)) (PMF.pure (s,d)) =
      (PMF.uniformOfFintype (Fin ell → F)).map (fun v ↦ (sampled M s v,d+ell)) := by
  obtain ⟨lh,ld⟩:=placed_append loc
  let t:=controlState drawHead s
  have h:=control_run P 64 drawHead s lh pc live
  have r1 : t.naturals 61=9*span ell M := by change s.naturals 171+s.naturals 193=_; rw [r.zero,Nat.add_zero]; exact r.buffer 1 (by decide)
  have r2 : t.naturals 60=9*span ell M+ell := by
    change (s.naturals 171+s.naturals 193)+s.naturals 151=_; rw [r.zero,Nat.add_zero,r.columns,r.buffer 1 (by decide)]
  have pos : t.pc=67 := by change s.pc+1+1+1=67; rw [pc]
  have law0 : ANTLocal.Ch20.Proposal.continueCountedKernel P 3 (s,d)=PMF.pure (t,d):=h.counted d
  rw [advance_add,advance_pure_eq_continuation,law0]
  exact drawWindowCode_law P t 67 80 (9*span ell M) ell d pos live r1 rfl r2 ld

theorem sample_properties (ell M : ℕ) (s : State F) (seq : ℕ → Fin ell → F) (g : F[X]) (v : Fin ell → F)
    (live : s.status=.running) (r : env s ell M) (mat : matrixSaved s ell M seq) (poly : polySaved s ell M g)
    (dg : g.natDegree≤min M ell) (dm : dimensions ell M) (room : s.fieldSpace≤capacity ell M) :
    let y:=sampled M s v
    y.pc=80 ∧ y.status=.running ∧ env y ell M ∧
    (∀ k, 150≤k → y.naturals k=s.naturals k) ∧
    matrixSaved y ell M seq ∧ polySaved y ell M g ∧
    (∀ i : Fin ell, y.fields (9*span ell M+i.val)=v i) ∧
    y.fieldOps=s.fieldOps ∧ y.fieldSpace≤capacity ell M := by
  let t:=controlState drawHead s
  obtain ⟨atY,st,ops,space,ns⟩:=drawnWindow_controls t 67 80 (9*span ell M) v
  obtain ⟨sample,frame⟩:=drawnWindow_cells t 67 80 (9*span ell M) v
  have nr (j : ℕ) (hj : 150≤j) : (sampled M s v).naturals j=s.naturals j := by
    change (drawnWindow t 67 80 _ v).naturals j=_
    rw [ns j (by omega) (by omega)]
    simp (disch := omega) [t,drawHead,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have pos:=dm.size
  dsimp only
  refine ⟨atY,st.trans live,r.frame (fun j hj _ _ _ ↦ nr j (by omega)),nr,?_,?_,sample,ops,?_⟩
  · intro i hi j
    have m:=matrix_window hi j.isLt
    exact (frame _ (Or.inl (by omega))).trans (mat i hi j)
  · intro j hj
    have h:=poly_window dm dg hj
    exact (frame _ (Or.inl (by omega))).trans (poly j hj)
  · rw [show (sampled M s v).fieldSpace=_ from space,drawWindowPeak,if_neg (Nat.ne_of_gt dm.cols)]
    have cl:=dm.cols_lt
    change max s.fieldSpace (9*span ell M+ell)≤24*span ell M
    change s.fieldSpace≤24*span ell M at room
    omega
end ANTLocal.Ch18.MPReal
