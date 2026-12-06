/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLInputBounds
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLInput
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BinaryMerge
open ANT.Ch4.TwoSquaresMachine.InputRelocation (instructions)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

def archive (l:ℕ):ℕ:=8192+2048*l
def storeCap (l:ℕ):ℕ:=8192+2049*l

def finishWrites:List ControlWrite:=[
  ⟨0,.add,reg 1,imm (-1)⟩,⟨0,.mul,reg 0,imm 2049⟩,
  ⟨0,.add,reg 0,imm 8191⟩,⟨1,.add,reg 1,imm (-2)⟩]
def prefixWrites:List ControlWrite:=.literal 1 2::(scanWrites 5++finishWrites)
def inputCode:Program:=RandomIntRAM.deterministicCode ((controlTape prefixWrites).emit 0)++instructions 15

private theorem trace_append {B:ℕ} {cs ds:List ControlWrite} {m a z:Memory}
    (h:ControlTrace B cs m a) (k:ControlTrace B ds a z):ControlTrace B (cs++ds) m z:=by
  induction h with
  | empty=>exact k
  | next left right value fits rest ih=>exact .next left right value fits (ih k)

theorem span_payload (xs:List ℤ):span (xs.map (fun x=>(binaryDigits x.natAbs).length))=(xs.flatMap serializeInteger).length:=by
  induction xs with
  | nil=>simp[span]
  | cons x xs ih=>simpa only[span,List.map_cons,List.sum_cons,List.map_map,List.flatMap_cons,List.length_append,serializeInteger,List.length_cons,List.length_map,Nat.add_assoc,Nat.add_comm 2]using congrArg (fun n=>(binaryDigits x.natAbs).length+2+n) ih

private theorem finish_trace (l B:ℕ) (m:Memory) (lp:2 ≤ l) (bound:storeCap l ≤ B)
    (ptr:m 1=((l+1:ℕ):ℤ)):
    ∃z,ControlTrace B finishWrites m z ∧ z 1=((l-1:ℕ):ℤ) ∧
      z 0=((l-1+archive l:ℕ):ℤ) ∧ (∀j,2 ≤ j → z j=m j):=by
  let a:=Function.update m 0 (l:ℤ)
  let b:=Function.update a 0 ((2049*l:ℕ):ℤ)
  let c:=Function.update b 0 ((l-1+archive l:ℕ):ℤ)
  let z:=Function.update c 1 ((l-1:ℕ):ℤ)
  have fit:2049*l ≤ B:=by dsimp[storeCap]at bound;omega
  have far:l-1+archive l ≤ B:=by dsimp[archive,storeCap]at bound ⊢;omega
  have trace:ControlTrace B finishWrites m z:=by
    apply ControlTrace.next (x:=((l+1:ℕ):ℤ)) (y:=(-1)) (z:=(l:ℤ))
    · exact congrArg some ptr
    · rfl
    · simp[arithmetic]
    · change l ≤ B;omega
    change ControlTrace B (finishWrites.drop 1) a z
    apply ControlTrace.next (x:=(l:ℤ)) (y:=2049) (z:=((2049*l:ℕ):ℤ))
    · exact congrArg some (Function.update_self ..)
    · rfl
    · simp[arithmetic];ring
    · exact_mod_cast fit
    change ControlTrace B (finishWrites.drop 2) b z
    apply ControlTrace.next (x:=((2049*l:ℕ):ℤ)) (y:=8191) (z:=((l-1+archive l:ℕ):ℤ))
    · exact congrArg some (Function.update_self ..)
    · rfl
    · simp only[arithmetic,Option.some.injEq];dsimp[archive];omega
    · exact_mod_cast far
    change ControlTrace B (finishWrites.drop 3) c z
    apply ControlTrace.next (x:=((l+1:ℕ):ℤ)) (y:=(-2)) (z:=((l-1:ℕ):ℤ))
    · simpa only[c,b,a,ANTLocal.IntRAM.read,Function.update_of_ne (by decide:1≠0)]using congrArg some ptr
    · rfl
    · simp only[arithmetic,Option.some.injEq];omega
    · change l-1 ≤ B;omega
    exact .empty _
  refine ⟨z,trace,by simp[z],by simp[z,c],?_⟩
  intro j hj;simp only[z,c,b,a,Function.update_of_ne (by omega:j≠1),Function.update_of_ne (by omega:j≠0)]

theorem input_run (P:Program) (xs:List ℤ) (five:xs.length=5) (loc:Placed P 0 inputCode):
    let l:=(serialize xs).length
    ∃z,BoundedPath P ⟨0,inputMemory xs⟩ ⟨20,z⟩ (5*l+16) (storeCap l) ∧
      z 0=((archive l+1:ℕ):ℤ) ∧ z 1=1 ∧
      (∀j,2 ≤ j → j<l → z (archive l+j)=inputMemory xs j) ∧
      (∀j,2 ≤ j → (j<archive l+2∨archive l+l ≤ j) → z j=inputMemory xs j):=by
  dsimp only
  let l:=(serialize xs).length
  let B:=storeCap l
  let original:=inputMemory xs
  let start:=Function.update original 1 2
  have lp:2 ≤ l:=by have h:=payload_count xs;dsimp[l,serialize];omega
  have small:StoreBound B original:=fun i=>(input_memory_bound xs i).trans (by dsimp[B,storeCap];omega)
  have chain:HeaderChain start 2 (xs.map (fun z=>(binaryDigits z.natAbs).length)):=by
    apply chain_transport (by simpa using encoded_chain [] xs)
    intro j hj;simp only[start,original,Function.update_of_ne (by omega:j≠1)]
  have span:2+SEDLInput.span (xs.map (fun z=>(binaryDigits z.natAbs).length))=l+1:=by
    rw[span_payload];dsimp[l,serialize];omega
  obtain ⟨a,scan,ap,af⟩:=scan_trace (xs.map (fun z=>(binaryDigits z.natAbs).length)) 2 B start (by decide)
    (by rw[span];dsimp[B,storeCap];omega) (by simp[start]) chain
  have ap':a 1=((l+1:ℕ):ℤ):=by simpa only[span]using ap
  obtain ⟨b,finish,bs,bd,bf⟩:=finish_trace l B a lp le_rfl ap'
  have fullTrace:ControlTrace B prefixWrites original b:=by
    apply ControlTrace.literal (by change 2 ≤ B;dsimp[B,storeCap];omega)
    apply trace_append
    · simpa only[List.length_map,five]using scan
    · exact finish
  obtain ⟨first,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode ((controlTape prefixWrites).emit 0)) loc
  have here:Occurs P 0 (controlTape prefixWrites):=fun i=>first i.val i.isLt
  have initial:=controlTape_run P 0 B prefixWrites original b here fullTrace small
  have begin:BoundedPath P ⟨0,original⟩ ⟨15,b⟩ 15 B:=by simpa[prefixWrites,scanWrites,finishWrites]using initial
  have loop:∀j:Fin 5,P.getD (15+j.val) .halt=(instructions 15).getD j.val .halt:=fun j=>rest j.val j.isLt
  have unmodified (j:ℕ) (hj:2 ≤ j):b j=original j:=(bf j hj).trans ((af j (by omega)).trans (by simp[start,Function.update_of_ne (by omega:j≠1)]))
  obtain ⟨z,tail,z0,z1,copied,frame⟩:=relocate_loop loop (show 0<archive l by dsimp[archive];omega)
    (l-1) (by omega) le_rfl (by dsimp[archive,B,storeCap];omega) b (boundedPath_final begin)
    (⟨bs,bd,fun j hj _=>unmodified j hj,by omega⟩:Invariant original (archive l) (l-1) (l-1) b)
  refine ⟨z,boundedPath_mono (boundedPath_trans begin tail) (by omega),z0,z1,?_,?_⟩
  · intro j lo hi;simpa only[Nat.add_comm]using copied j lo (by omega)
  · intro j lo away
    change j<archive l+2 ∨ archive l+l ≤ j at away
    apply Eq.trans (frame j (by omega) (by omega) ?_) (unmodified j lo)
    rcases away with near|far
    · exact .inl near
    · exact .inr (by omega)
end ANTLocal.Ch15.SEDLInput
end
