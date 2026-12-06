/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPPorts
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

/-- The caller's operand ports are registers 150+n. All row-kernel setup
writes go to named low registers. -/
structure spec where
  l : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  dst : ℕ
  tmp : ℕ

def movePort (dst ix : ℕ) : NatCommand := .add dst (150+ix) 193

def rowHeader (a : spec) : List NatCommand :=
  [movePort 0 a.l,movePort 10 a.r,movePort 19 a.a,movePort 13 a.b,
   movePort 4 a.u,movePort 5 a.v,movePort 12 a.w,movePort 14 a.dst,movePort 8 a.tmp,
   .constant 6 1,.constant 11 0]

private theorem read_header (a : spec) (s : State F) (zero : s.naturals 193=0) :
    let z:=controlState (rowHeader a) s
    let get:=fun n ↦ s.naturals (150+n)
    MPDense.MatrixRegs z (get a.l) (get a.r) (get a.a) (get a.b) (get a.u) (get a.v)
      (get a.w) (get a.dst) (get a.tmp) ∧ z.naturals 11=0 ∧
      ∀ n, 150≤n → z.naturals n=s.naturals n := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals try intro n hn
  all_goals simp (disch := omega) [rowHeader,movePort,controlState,NatCommand.apply,NatCommand.effect,
    Function.update_of_ne,zero]

def rowStage (a : spec) (e ret : ℕ) : Program :=
  controlCode (rowHeader a) ++ deterministic (MPDense.rowsCode (e+11) ret)

/-- Put the operand ports into the kernel, run all its rows, and return to the
actual continuation, preserving every outer register. -/
theorem row_stage (P : Program) (a : spec) (e ret : ℕ) (s : State F)
    (loc : Placed P e (rowStage a e ret)) (pc : s.pc=e) (live : s.status=.running)
    (zero : s.naturals 193=0) (cap : ℕ)
    {L R A B U V W D T : ℕ}
    (hl : s.naturals (150+a.l)=L) (hr : s.naturals (150+a.r)=R)
    (ha : s.naturals (150+a.a)=A) (hb : s.naturals (150+a.b)=B)
    (hu : s.naturals (150+a.u)=U) (hv : s.naturals (150+a.v)=V)
    (hw : s.naturals (150+a.w)=W) (hd : s.naturals (150+a.dst)=D)
    (ht : s.naturals (150+a.tmp)=T)
    (space : s.fieldSpace≤cap) (outroom : D+R≤cap) (troom : T<cap) (tsep : T<D ∨ D+R≤T)
    (af : ∀ j<L, A+j*U<cap ∧ (A+j*U<D ∨ D+R≤A+j*U) ∧ A+j*U≠T)
    (bf : ∀ i<R, ∀ j<L, B+i*W+j*V<cap ∧ (B+i*W+j*V<D ∨ D+R≤B+i*W+j*V) ∧ B+i*W+j*V≠T) :
    ∃ n y, DetPath P s y n ∧ y.pc=ret ∧ y.status=.running ∧
      (∀ k, 150≤k → y.naturals k=s.naturals k) ∧
      (∀ i<R, y.fields (D+i)= ∑ j ∈ Finset.range L, s.fields (A+j*U)*s.fields (B+i*W+j*V)) ∧
      (∀ k, (k<D ∨ D+R≤k) → k≠T → y.fields k=s.fields k) ∧
      y.fieldOps=s.fieldOps+2*L*R ∧ y.fieldSpace≤cap := by
  obtain ⟨h1,h2⟩:=placed_append loc
  let start:=controlState (rowHeader a) s
  have p1:=control_run P e (rowHeader a) s h1 pc live
  obtain ⟨p,l,f,c,r⟩:=controlledState_frame (rowHeader a) s
  obtain ⟨regs,ix,nats⟩:=read_header a s zero
  simp only [hl,hr,ha,hb,hu,hv,hw,hd,ht] at regs
  have atentry : start.pc=e+11 := by exact p.trans (by rw [pc]; rfl)
  have startLive : start.status=.running := l.trans live
  have port : MPDense.RowsPlaced (RandomFieldRAM.deterministicCode P) (e+11) ret := placed_code h2
  obtain ⟨done,go,ns,values,frame,ops,room⟩:=
    MPDense.rows_run_framed (RandomFieldRAM.deterministicCode P) _ _ start
      port regs atentry startLive ix (r.trans_le space) outroom troom tsep af bf
  have actual:=path_of_running P start _ go
  refine ⟨_,_,p1.trans actual,done,go,?_,?_,?_,ops.trans ?_,room⟩
  · intro k hk
    exact (ns k (by omega) (by omega) (by omega) (by omega) (by omega)).trans (nats k hk)
  · intro i hi
    simpa only [show start.fields=s.fields from f] using values i hi
  · intro k h u
    exact (frame k h u).trans (congrFun f k)
  · rw [show start.fieldOps=s.fieldOps from c]
end ANTLocal.Ch18.MPReal
