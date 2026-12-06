/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ZeroBank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.RadicalProduct
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp.Machine Polynomial
theorem advance_path {F : Type*} [Field F] {P : Program} (I : FieldRAM.Input F)
    {s z : State F} {n t : ℕ} (p : DetPath P s z n)
    (start : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s) :
    FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+n)=z := by
  induction p generalizing t with
  | nil _ => exact start
  | @cons s v z n op fetch tick tail ih =>
    have mid : FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+1)=v := by
      rw [FieldRAM.run,start,tick]
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih mid

def pre : List NatCommand := [.constant ctlZero 0,.constant ctlOne 1,
  .add zeroLen 8 0,.copy zeroPtr 11,.constant 4 0]
def recycle : List NatCommand := [.constant ctlZero 0,.constant ctlOne 1,.copy moveSrc 11,
  .copy moveDst 9,.add moveCount 8 0,.sub moveCount moveCount ctlOne]
def advance : List NatCommand := [.add 10 10 0,.add 8 8 0,.sub 8 8 ctlOne]

def iteration (e : ℕ) : Program := controlCode pre ++
  zeroCode (e+5) ++ deterministic (schoolbookMulCode (e+10)) ++
  controlCode recycle ++ deterministic (moveCode (e+34)) ++ controlCode advance

structure IterationInput {F : Type*} [Field F] (s : State F) (e m n A B C T : ℕ) (a b : F[X]) : Prop where
  pc : s.pc=e
  live : s.status=.running
  leftWidth : s.naturals 8=m
  rightWidth : s.naturals 0=n
  leftBase : s.naturals 9=A
  rightBase : s.naturals 10=B
  outputBase : s.naturals 11=C
  scratch : s.naturals 5=T
  leftData : ∀ i<m, s.fields (A+i)=a.coeff i
  rightData : ∀ i<n, s.fields (B+i)=b.coeff i

structure IterationOutput {F : Type*} [Field F] (s z : State F)
    (e m n A B C T : ℕ) (a b : F[X]) : Prop where
  pc : z.pc=e+43
  live : z.status=.running
  leftWidth : z.naturals 8=m+n-1
  leftBase : z.naturals 9=A
  rightBase : z.naturals 10=B+n
  outputBase : z.naturals 11=C
  scratch : z.naturals 5=T
  computed : ∀ i<m+n-1, z.fields (A+i)=(a*b).coeff i
  before : ∀ i<A, z.fields i=s.fields i
  ops : z.fieldOps=s.fieldOps+2*n*m
  space : z.fieldSpace ≤ max s.fieldSpace (T+1)

attribute [local irreducible] FieldRAM.run

theorem iteration_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e m n A B C T : ℕ) (a b : F[X]) (loc : Placed P e (iteration e))
    (h : IterationInput (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t) e m n A B C T a b)
    (da : a.natDegree<m) (db : b.natDegree<n)
    (fit : A+m+n≤C) (fitB : B+n≤A) (fitT : C+m+n≤T) :
    ∃ dt, IterationOutput (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t)
      (FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+dt)) e m n A B C T a b := by
  let raw := RandomFieldRAM.deterministicCode P
  let s := FieldRAM.run raw I t
  let u := controlState pre s
  obtain ⟨first,l5⟩ := placed_append (xs:=controlCode pre) (ys:=zeroCode (e+5) ++
    deterministic (schoolbookMulCode (e+10)) ++ controlCode recycle ++
    deterministic (moveCode (e+34)) ++ controlCode advance) (by simpa [iteration,List.append_assoc] using loc)
  obtain ⟨clear,l10⟩ := placed_append (xs:=zeroCode (e+5)) (ys:=deterministic (schoolbookMulCode (e+10)) ++
    controlCode recycle ++ deterministic (moveCode (e+34)) ++ controlCode advance) (by simpa [List.append_assoc] using l5)
  obtain ⟨mult,l28⟩ := placed_append (xs:=deterministic (schoolbookMulCode (e+10))) (ys:=controlCode recycle ++
    deterministic (moveCode (e+34)) ++ controlCode advance) (by simpa [List.append_assoc] using l10)
  obtain ⟨back,l34⟩ := placed_append (xs:=controlCode recycle) (ys:=deterministic (moveCode (e+34)) ++ controlCode advance)
    (by simpa [List.append_assoc] using l28)
  obtain ⟨copy,last⟩ := placed_append l34
  change Placed P (e+5) _ at clear
  change Placed P (e+10) _ at mult
  change Placed P (e+28) _ at back
  change Placed P (e+34) _ at copy
  change Placed P (e+40) _ at last
  have prePath := control_run P e pre s first h.pc h.live
  have hC : s.naturals 11=C := h.outputBase
  have hM : s.naturals 8=m := h.leftWidth
  have hN : s.naturals 0=n := h.rightWidth
  have hP : s.pc=e := h.pc
  have preAt : ZeroAt u (e+5) C (m+n) := by
    refine ⟨?_,h.live,?_,?_,?_,?_⟩ <;>
      simp [u,pre,controlState,NatCommand.apply,NatCommand.effect,NatCommand.copy,
        ctlZero,ctlOne,zeroPtr,zeroLen,hP,hM,hN,hC] <;>
      first | exact h.pc | rfl
  obtain ⟨v,vPath,vAt,vNat,vOps,vSpace,zeros,vFrame⟩ := zero_run P _ _ _ u clear preAt
  have uv : FieldRAM.run raw I (t+(5+(5*(m+n)+1)))=v :=
    advance_path I (prePath.trans vPath) rfl
  let t0 := t+(5+(5*(m+n)+1))
  have v0 : FieldRAM.run raw I t0=v := uv
  have keep (i : ℕ) (small : i<13) (row : i≠4) : v.naturals i=s.naturals i := by
    rw [vNat i (by unfold zeroPtr;omega) (by unfold zeroLen;omega)]
    simp [u,pre,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      row, show i≠ctlZero by unfold ctlZero;omega,show i≠ctlOne by unfold ctlOne;omega,
      show i≠zeroPtr by unfold zeroPtr;omega,show i≠zeroLen by unfold zeroLen;omega]
  have row : v.naturals 4=0 := by rw [vNat 4 (by decide) (by decide)];rfl
  have vWidth := (keep 8 (by decide) (by decide)).trans h.leftWidth
  have vn := (keep 0 (by decide) (by decide)).trans h.rightWidth
  have va := (keep 9 (by decide) (by decide)).trans h.leftBase
  have vb := (keep 10 (by decide) (by decide)).trans h.rightBase
  have vc := (keep 11 (by decide) (by decide)).trans h.outputBase
  have vt := (keep 5 (by decide) (by decide)).trans h.scratch
  have reads (k : ℕ) (hk : k<18) : raw[(e+10)+k]?=(schoolbookMulCode (e+10))[k]? := by
    have hk' : k<(schoolbookMulCode (e+10)).length := hk
    have hop := List.getElem?_eq_getElem hk'
    rw [hop];exact det_fetch (placed_det mult hop)
  have L (i) (hi : i<m) : v.fields (A+i)=a.coeff i :=
    (vFrame _ (.inl (by omega))).trans (h.leftData i hi)
  have R (i) (hi : i<n) : v.fields (B+i)=b.coeff i :=
    (vFrame _ (.inl (by omega))).trans (h.rightData i hi)
  let t1 := t0+m*(12+7*n)+1
  let w := FieldRAM.run raw I t1
  have facts := schoolbookMul_polynomial_correct raw I t0 (e+10) m n A B C T a b reads
  rw [v0] at facts
  obtain ⟨wp,ws,wo,wa,wframe,wdata⟩ := facts vAt.pc vAt.live vWidth vn row va vb vc vt
    (by omega) (by omega) fitT da db L R zeros
  have regs := schoolbookMul_correct raw I t0 (e+10) m n A B C T reads
  rw [v0] at regs
  obtain ⟨_,_,_,_,_,_,wm,wn,_,wA,wB,wC,wT⟩ := regs vAt.pc vAt.live vWidth vn row va vb vc vt
    (by omega) (by omega) fitT
  change w.pc=(e+10)+18 at wp
  change w.status=.running at ws
  change w.naturals 8=m at wm
  change w.naturals 0=n at wn
  change w.naturals 9=A at wA
  change w.naturals 10=B at wB
  change w.naturals 11=C at wC
  change w.naturals 5=T at wT
  let x := controlState recycle w
  have xp := control_run P (e+28) recycle w back wp ws
  have xAt : MoveAt x (e+34) C A (m+n-1) := by
    refine ⟨?_,ws,?_,?_,?_,?_,?_⟩ <;>
      simp [x,recycle,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
        moveSrc,moveDst,moveCount,ctlZero,ctlOne,wp,wm,wn,wA,wC]
  obtain ⟨y,yp,yAt,yNat,yo,ya,yd,yframe⟩ := move_run P _ _ _ _ x copy xAt (.inr (by omega))
  let z := controlState advance y
  have zp := control_run P _ advance y last yAt.pc yAt.running
  have tEnd : FieldRAM.run raw I (t1+(6+((6*(m+n-1)+1)+3)))=z :=
    advance_path I (xp.trans (yp.trans zp)) rfl
  have yLow (i) (small : i<13) : y.naturals i=w.naturals i := by
    rw [yNat i (by unfold moveSrc;omega) (by unfold moveDst;omega) (by unfold moveCount;omega)]
    simp [x,recycle,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      show i≠moveSrc by unfold moveSrc;omega,show i≠moveDst by unfold moveDst;omega,
      show i≠moveCount by unfold moveCount;omega,show i≠ctlZero by unfold ctlZero;omega,
      show i≠ctlOne by unfold ctlOne;omega]
  have yN := (yLow 0 (by decide)).trans wn
  have yM := (yLow 8 (by decide)).trans wm
  have yB := (yLow 10 (by decide)).trans wB
  refine ⟨(5+(5*(m+n)+1))+(m*(12+7*n)+1)+(6+((6*(m+n-1)+1)+3)),?_⟩
  rw [show t+((5+(5*(m+n)+1))+(m*(12+7*n)+1)+(6+((6*(m+n-1)+1)+3))) =
        t1+(6+((6*(m+n-1)+1)+3)) by dsimp [t1,t0];omega,tEnd]
  refine ⟨?_,yAt.running,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change y.pc+1+1+1=_
    rw [yAt.pc]
  · simp [z,advance,controlState,NatCommand.apply,NatCommand.effect,yN,yM,yAt.one]
  · exact (yLow 9 (by decide)).trans wA
  · simp [z,advance,controlState,NatCommand.apply,NatCommand.effect,yN,yB]
  · exact (yLow 11 (by decide)).trans wC
  · exact (yLow 5 (by decide)).trans wT
  · intro i hi
    exact (yd i hi).trans (wdata i (by omega))
  · intro i hi
    exact ((yframe _ (.inl hi)).trans (wframe _ (by omega) (.inl (by omega)))).trans
      (vFrame _ (.inl (by omega)))
  · exact yo.trans (wo.trans (by rw [vOps];rfl))
  · change z.fieldSpace≤_
    change y.fieldSpace≤max s.fieldSpace (T+1)
    change w.fieldSpace≤_ at wa
    change y.fieldSpace≤max w.fieldSpace _ at ya
    change v.fieldSpace≤max s.fieldSpace _ at vSpace
    omega

end ANTLocal.Ch20.Berlekamp.RadicalProduct
end
