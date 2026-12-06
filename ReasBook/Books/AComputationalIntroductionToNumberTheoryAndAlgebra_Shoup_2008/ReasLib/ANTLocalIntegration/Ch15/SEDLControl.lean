/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim.Control
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

inductive Arg where | lit (z:ℤ) | adr (i:ℕ) deriving DecidableEq
def Arg.read (m:Memory) : Arg → ℤ | .lit z=>z | .adr n=>m n
def Arg.operand : Arg → Operand | .lit z=>imm z | .adr n=>reg n
inductive Op where | add | mul | sub deriving DecidableEq
def Op.apply : Op→ℤ→ℤ→ℤ | .add=> (·+·) | .mul => (·*·) | .sub => (·-·)
def Op.arith : Op→Arithmetic | .add=>.add | .mul=>.mul | .sub=>.sub
structure Cmd where
  dst : ℕ
  op : Op
  left : Arg
  right : Arg
def Cmd.value (c:Cmd) (m:Memory) : ℤ:= c.op.apply (c.left.read m) (c.right.read m)
def Cmd.emit (c:Cmd):Instruction := .arithmetic c.op.arith c.left.operand c.right.operand (.direct c.dst)
def Cmd.apply (c:Cmd) (m:Memory):Memory:=Function.update m c.dst (c.value m)
def cp (src target:ℕ):Cmd:=⟨target,.add,.adr src,.lit 0⟩
def put (target:ℕ) (value:ℤ):Cmd:=⟨target,.add,.lit value,.lit 0⟩
def plus (a b dest:ℕ):Cmd:=⟨dest,.add,.adr a,.adr b⟩
def times (a b dest:ℕ):Cmd:=⟨dest,.mul,.adr a,.adr b⟩
def dec (a b dest:ℕ):Cmd:=⟨dest,.sub,.adr a,.adr b⟩
def offset (a dest:ℕ) (z:ℤ):Cmd:=⟨dest,.add,.adr a,.lit z⟩
def eval : List Cmd→Memory→Memory
  | [],m=>m
  | c::cs,m=>eval cs (c.apply m)
def Fits (B:ℕ): List Cmd→Memory→Prop
  | [],_=>True
  | c::cs,m=>(c.value m).natAbs≤B ∧ Fits B cs (c.apply m)
def tape (cs:List Cmd):Program:=cs.map Cmd.emit

private theorem read_arg (m:Memory) (a:Arg): ANTLocal.IntRAM.read m a.operand=some (a.read m):=by cases a <;> rfl

theorem execute (P:Program) (pc B:ℕ) (m:Memory) (cs:List Cmd) (loc:Placed P pc (tape cs))
    (fit:Fits B cs m) (safe:StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+cs.length,eval cs m⟩ cs.length B := by
  induction cs generalizing m pc with
  | nil => exact path_refl safe
  | cons c cs ih =>
    have hd:P.getD pc .halt=c.emit:=loc 0 (by simp [tape])
    have step : BoundedPath P ⟨pc,m⟩ ⟨pc+1,c.apply m⟩ 1 B:=
      registerWrite_path hd (read_arg m c.left) (read_arg m c.right)
        (by cases c with | mk dest op a b=>cases op <;> rfl) rfl safe fit.1
    have tail:Placed P (pc+1) (tape cs):=by
      intro i hi
      have e:=loc (i+1) (by simpa [tape] using hi)
      simpa only [tape,List.map_cons,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using e
    have rest:=ih (pc+1) (c.apply m) tail fit.2 (boundedPath_final step)
    simpa only [eval,List.length_cons,Nat.add_assoc,Nat.add_comm 1 cs.length] using boundedPath_trans step rest

theorem frame (cs:List Cmd) (m:Memory) (j:ℕ) (avoid:∀c∈cs,j≠c.dst): eval cs m j=m j:=by
  induction cs generalizing m with
  | nil=>rfl
  | cons c cs ih=>
    have old:=ih (c.apply m) (fun a ha=>avoid a (List.mem_cons_of_mem _ ha))
    exact old.trans (Function.update_of_ne (avoid c (List.mem_cons_self ..)) _ _)
end ANTLocal.Ch15.SEDLElim.Control
