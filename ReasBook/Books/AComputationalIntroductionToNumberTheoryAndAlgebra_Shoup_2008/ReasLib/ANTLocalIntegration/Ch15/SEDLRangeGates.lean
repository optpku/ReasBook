/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTripleDraw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFResidueGuard
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLSampler
open ANTLocal.IntRAM AKS.IntProgram AKS.PowerRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BitRAM (NaturalWord)

structure Gate where
  lhs:ℕ
  rhs:ℕ
  width:ℕ
structure Values where
  a:ℕ
  b:ℕ
  w:ℕ
  x:ℕ
  y:ℕ
structure Operands (p:Gate) (v:Values) (B:ℕ) (m:Memory):Prop where
  lhs : 187 ≤ p.lhs
  rhs : 187 ≤ p.rhs
  bigA : 259 ≤ v.a
  bigB : 259 ≤ v.b
  roomA : v.a+v.w ≤ B
  roomB : v.b+v.w ≤ B
  a : m p.lhs=(v.a:ℤ)
  b : m p.rhs=(v.b:ℤ)
  width : m p.width=(v.w:ℤ)
  widthPort : 187 ≤ p.width
  wordA : NaturalWord m v.a v.w v.x
  wordB : NaturalWord m v.b v.w v.y

def cut (pc yes no:ℕ) (g:Gate):Program:=[assign (reg g.width) cmpRemaining]++compareCode (pc+1) g.lhs g.rhs yes no no

def Frame (m z:Memory):Prop:=∀j,187 ≤ j→z j=m j
theorem Operands.keep {p v B m z} (h:Operands p v B m) (frame:Frame m z):Operands p v B z:=by
  exact ⟨h.lhs,h.rhs,h.bigA,h.bigB,h.roomA,h.roomB,(frame _ h.lhs).trans h.a,(frame _ h.rhs).trans h.b,
    (frame _ h.widthPort).trans h.width,h.widthPort,h.wordA.transport (fun i _=>frame _ (by have:=h.bigA;omega)),
    h.wordB.transport (fun i _=>frame _ (by have:=h.bigB;omega))⟩

theorem cut_run (P:Program) (pc yes no B:ℕ) (g:Gate) (v:Values) (m:Memory) (site:Placed P pc (cut pc yes no g))
    (ops:Operands g v B m) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨if v.x<v.y then yes else no,z⟩ (2+7*v.w) B ∧ Frame m z:=by
  obtain ⟨head,code⟩:=placed_append (xs:=[assign (reg g.width) cmpRemaining]) site
  let s:=Function.update m cmpRemaining (v.w:ℤ)
  have p0:BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B:=assign_path (head 0 (by change 0<1;decide)) (congrArg some ops.width) safe
    (by change v.w ≤ B;have:=ops.roomA;omega)
  have keep (j:ℕ) (hi:187≤j):s j=m j:=Function.update_of_ne (by dsimp [cmpRemaining];omega : j≠cmpRemaining) _ _
  obtain ⟨z,p1,fr⟩:=compare_words_run P (pc+1) g.lhs g.rhs v.a v.b v.w v.x v.y B yes no no s code ops.bigA ops.bigB ops.roomA ops.roomB
    (by have:=ops.lhs;dsimp [cmpRemaining,cmpA,cmpB];omega) (by have:=ops.rhs;dsimp [cmpRemaining,cmpA,cmpB];omega)
    ((keep _ ops.lhs).trans ops.a) ((keep _ ops.rhs).trans ops.b) (Function.update_self ..)
    (ops.wordA.transport (fun i _=>keep _ (by have:=ops.bigA;omega))) (ops.wordB.transport (fun i _=>keep _ (by have:=ops.bigB;omega))) (boundedPath_final p0)
  exact ⟨z,by simpa only [ite_self,Nat.one_add] using boundedPath_mono (boundedPath_trans p0 p1) (show 1+(1+7*v.w) ≤ 2+7*v.w by omega),
    fun j hj=>(fr _ (by dsimp [cmpRemaining];omega) (by dsimp [cmpA];omega) (by dsimp [cmpB];omega)).trans (keep j hj)⟩

def gates (yes no:ℕ):ℕ→List Gate→Program
  | _,[]=>[jump yes]
  | pc,g::gs=>cut pc (pc+8) no g++gates yes no (pc+8) gs
def ticks (ds:List (Gate×Values)):ℕ:=(ds.map fun d=>2+7*d.2.w).sum+1

theorem gates_run (P:Program) (yes no B:ℕ) (ds:List (Gate×Values)):
    ∀ pc m,Placed P pc (gates yes no pc (ds.map Prod.fst))→(∀d∈ds,Operands d.1 d.2 B m)→StoreBound B m→
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨if ∀d∈ds,d.2.x<d.2.y then yes else no,z⟩ (ticks ds) B ∧ Frame m z:=by
  classical
  induction ds with
  | nil=>
    intro pc m loc _ safe
    have hit:P.getD pc .halt=jump yes:=loc 0 (by change 0<1;decide)
    refine ⟨m,?_,fun _ _=>rfl⟩
    simp only [List.not_mem_nil,false_implies,implies_true,if_true,ticks,List.map_nil,List.sum_nil,Nat.zero_add]
    exact unchangedStep (by rw [step,hit];rfl) safe
  | cons d ds ih=>
    intro pc m loc inputs safe
    obtain ⟨first,rest⟩:=placed_append (xs:=cut pc (pc+8) no d.1) loc
    obtain ⟨u,cutPath,frame⟩:=cut_run P pc (pc+8) no B d.1 d.2 m first (inputs d (.head ..)) safe
    have dest:(∀p∈d::ds,p.2.x<p.2.y)↔d.2.x<d.2.y ∧ ∀p∈ds,p.2.x<p.2.y:=List.forall_mem_cons
    by_cases go:d.2.x<d.2.y
    · rw [if_pos go] at cutPath
      obtain ⟨z,path,fr⟩:=ih (pc+8) u rest (fun p hp=>(inputs p (.tail _ hp)).keep frame) (boundedPath_final cutPath)
      refine ⟨z,?_,fun i hi=>(fr i hi).trans (frame i hi)⟩
      simpa only [dest,go,true_and,ticks,List.map_cons,List.sum_cons,Nat.add_assoc] using boundedPath_trans cutPath path
    · rw [if_neg go] at cutPath
      refine ⟨u,?_,frame⟩
      simp only [dest,go,false_and,if_false]
      exact boundedPath_mono cutPath (by simp [ticks];omega)

end ANTLocal.Ch15.SEDLSampler
