/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundExit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundFront
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]
open scoped Classical

structure backPlacement (P : Program) : Prop where
  setup : Placed P 1536 (controlCode productWidths)
  zero : Placed P 1541 (arrStage zerosRight 1541 1560)
  fill : Placed P 1560 (arrStage copyRight 1560 1580)
  reverse : Placed P 1580 (arrStage reverseLeft 1580 1600)
  mult : Placed P 1600 (rowStage productPort 1600 1640)
  archive : Placed P 1640 (arrStage saveCandidate 1640 1660)
  pair : Placed P 1660 (rowStage pairingPort 1660 1690)
  scan : Placed P 1690 testCode
  output : Placed P 1720 (arrStage emitCandidate 1720 1740)
  done : Placed P 1740 finalCode
  retry : Placed P 1760 retryCode

/-- Join the real scalar output to multiplication, to the re-archived
candidate and finally to every coordinate of the source stopping test. -/
theorem product_to_test {P : Program} (cfg : backPlacement P) (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (g u : F[X]) (gm : g≠0) (um : u≠0) (dm : dimensions ell M)
    (bd : g.natDegree+u.natDegree≤min M ell) (s : State F) (pc : s.pc=1536)
    (lv : s.status=.running) (r : env s ell M) (left : s.naturals 159=g.natDegree)
    (uw : s.naturals 2=u.natDegree+1) (uc : ∀ i≤u.natDegree,s.fields (2*i)=u.coeff i)
    (mat : matrixSaved s ell M seq) (gp : polySaved s ell M g) (room : s.fieldSpace≤capacity ell M) :
    let d:=g.natDegree
    let b:=u.natDegree
    ∃ n y, DetPath P s y n ∧ y.pc=(if MPProcess.firstCombination seq (g*u)=0 then 1720 else 1760) ∧
      y.status=.running ∧ productRegs y ell M d b ∧ matrixSaved y ell M seq ∧ polySaved y ell M (g*u) ∧
      (∀ i≤d+b,y.fields (14*span ell M+i)=(g*u).coeff i) ∧
      y.fieldOps≤s.fieldOps+2*(d+1)*(d+b+1)+2*(d+b+1)*ell+ell ∧ y.fieldSpace≤capacity ell M := by
  classical
  dsimp only
  let S:=span ell M
  let d:=g.natDegree
  let b:=u.natDegree
  have rl : 2*min M ell+4<S:=dm.rows_lt
  have dg : d≤min M ell:=by change d+b≤min M ell at bd; omega
  have hp : (g*u).natDegree=d+b:=natDegree_mul gm um
  let t:=controlState productWidths s
  have p:=control_run P 1536 productWidths s cfg.setup pc lv
  have tp : t.pc=1541 := by change s.pc+1+1+1+1+1=_; rw [pc]
  have rt:=set_product_regs s r left uw
  obtain ⟨_,s1,p1,pc1,l1,r1,zero,frame1,fee1,cap1⟩:=
    zero_right P t dm bd rt cfg.zero tp lv room
  have u1 (j : ℕ) (hj : j≤u.natDegree) : s1.fields (2*j)=u.coeff j := by
    have br : d+b≤min M ell:=bd
    change j≤b at hj
    exact (frame1 _ (by change 2*j<13*S; omega)).trans (uc j hj)
  obtain ⟨_,s2,p2,pc2,l2,r2,right,frame2,fee2,cap2⟩:=
    put_right P s1 u dm bd r1 cfg.fill pc1 l1 u1 zero cap1
  have g2 : polySaved s2 ell M g:=by
    intro j hj
    have b0:=poly_window dm dg hj
    change polyAddr ell M+2*j<6*S at b0
    have h : polyAddr ell M+2*j<13*S:=by omega
    exact (frame2 _ h).trans ((frame1 _ h).trans (gp j hj))
  obtain ⟨_,s3,p3,pc3,l3,r3,left3,frame3,fee3,cap3⟩:=
    reverse_left P s2 g dm bd r2 cfg.reverse pc2 l2 g2 cap2
  have right3 (j : ℕ) (hj : j≤2*d+b) : s3.fields (13*S+j)=(if d ≤ j then u.coeff (j-d) else 0) :=
    (frame3 _ (Or.inr (by change 12*S≤13*S+j; omega))).trans (right j hj)
  have mat3 : matrixSaved s3 ell M seq:=by
    intro i hi j
    have hb:=matrix_window hi j.isLt
    change matrixAddr ell M+2*(i*ell+j.val)<4*S at hb
    have h : matrixAddr ell M+2*(i*ell+j.val)<13*S:=by omega
    exact (frame3 _ (Or.inl (by change _<11*S; omega))).trans ((frame2 _ h).trans ((frame1 _ h).trans (mat i hi j)))
  obtain ⟨_,s4,p4,pc4,l4,r4,c4,m4,fee4,cap4⟩:=
    multiply_stage P s3 ell M seq g u dm bd cfg.mult pc3 l3 r3 left3 right3 mat3 cap3
  obtain ⟨_,s5,p5,pc5,l5,r5,m5,g5,c5,fee5,cap5⟩:=
    save_candidate P s4 seq (g*u) dm bd hp r4 cfg.archive pc4 l4 m4 c4 cap4
  obtain ⟨_,s6,p6,pc6,l6,r6,m6,g6,c6,coord,fee6,cap6⟩:=
    pair_candidate P s5 seq (g*u) dm bd hp r5 cfg.pair pc5 l5 m5 g5 c5 cap5
  obtain ⟨_,y,py,pp,go,ry,fld,fee,cap⟩:=scan_candidate P s6 seq (g*u) dm r6 cfg.scan pc6 l6 coord cap6
  refine ⟨_,y,p.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans py)))))),pp,go,ry,
    (fun i hi j ↦ (congrFun fld _).trans (m6 i hi j)),(fun i hi ↦ (congrFun fld _).trans (g6 i hi)),
    (fun i hi ↦ (congrFun fld _).trans (c6 i hi)),?_,cap⟩
  change s1.fieldOps=s.fieldOps at fee1
  rwa [fee6,fee5,fee4,fee3,fee2,fee1] at fee
end ANTLocal.Ch18.MPReal
