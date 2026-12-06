/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowDescriptor
import Mathlib.Tactic

/-! Advance the descriptor after a successful row and dispatch to the next
draw or to elimination at the end of the flag array. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLElim.Control

def cursorPorts : List ℕ := [232,234,239,243,255]
def moveCursor : List Cmd := [offset 232 251 2,times 251 243 251,Control.plus 234 251 234,
  offset 239 239 1,offset 258 256 234,offset 258 257 239]
def dispatch (again done_ : ℕ) : Program :=
  [.arithmetic .add (reg 234) (imm 0) (.indirect 256),.arithmetic .add (reg 239) (imm 0) (.indirect 257),
   .branch .eq (reg 239) (reg 255) done_,jump again]
def cursorCode (again done_ : ℕ) : Program := reload 0 cursorPorts ++ (tape moveCursor ++ dispatch again done_)

theorem cursor_run {P : Program} {pc B H k n d f last again done_ : ℕ} (m : Memory)
    (loc : Placed P pc (cursorCode again done_)) (anchor : m 258=(H:ℤ)) (high : 259≤H) (capH : H+255≤B)
    (readK : m (H+232)=(k:ℤ)) (readN : m (H+243)=(n:ℤ)) (row : m (H+234)=(d:ℤ))
    (flag : m (H+239)=(f:ℤ)) (endFlag : m (H+255)=(last:ℤ)) (fRoom : f+1≤B)
    (kRoom : k+2≤B) (dRoom : d+(k+2)*n≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if f+1=last then done_ else again,z⟩ 20 B ∧ z 258=(H:ℤ) ∧
      z (H+234)=((d+(k+2)*n:ℕ):ℤ) ∧ z (H+239)=((f+1:ℕ):ℤ) ∧
      ∀ j, 259≤j → j≠H+234 → j≠H+239 → z j=m j := by
  have a := placed_append (xs:=reload 0 cursorPorts) loc
  have b := placed_append (xs:=tape moveCursor) a.2
  have low (j : ℕ) (mem : j∈cursorPorts) : j≤255 := by simp [cursorPorts] at mem; omega
  obtain ⟨u,p1,regs,frame⟩ := reload_run cursorPorts pc m a.1 anchor high
    (fun j hj=>by have := low _ hj; omega) (fun j hj=>by have := low _ hj; omega) safe
  have head : u 258=(H:ℤ) := (frame _ (by decide) (by decide)).trans anchor
  have rK : u 232=(k:ℤ) := by simpa using (regs 232 (by decide)).trans (by simpa using readK)
  have rN : u 243=(n:ℤ) := by simpa using (regs 243 (by decide)).trans (by simpa using readN)
  have rD : u 234=(d:ℤ) := by simpa using (regs 234 (by decide)).trans (by simpa using row)
  have rF : u 239=(f:ℤ) := by simpa using (regs 239 (by decide)).trans (by simpa using flag)
  have rE : u 255=(last:ℤ) := by simpa using (regs 255 (by decide)).trans (by simpa using endFlag)
  let v := eval moveCursor u
  have num : (((k+2:ℕ):ℤ).natAbs≤B) ∧ ((((k+2)*n:ℕ):ℤ).natAbs≤B) ∧
      (((d+(k+2)*n:ℕ):ℤ).natAbs≤B) ∧ (((f+1:ℕ):ℤ).natAbs≤B) ∧ (((H+234:ℕ):ℤ).natAbs≤B) ∧
      (((H+239:ℕ):ℤ).natAbs≤B) := by simp only [Int.natAbs_natCast]; omega
  push_cast at num
  have fit : Fits B moveCursor u := by
    simpa [moveCursor,Fits,Cmd.apply,Cmd.value,Arg.read,Op.apply,Control.plus,offset,times,rK,rN,rD,rF,head] using num
  have p2 := execute P (pc+10) B u moveCursor b.1 fit (boundedPath_final p1)
  have vals : v 234=((d+(k+2)*n:ℕ):ℤ) ∧ v 239=((f+1:ℕ):ℤ) ∧ v 256=((H+234:ℕ):ℤ) ∧ v 257=((H+239:ℕ):ℤ) := by
    simp [v,moveCursor,eval,Cmd.apply,Cmd.value,Arg.read,Op.apply,Control.plus,offset,times,rK,rN,rD,rF,head]
  have fr (j : ℕ) (hj : j=255 ∨ 258≤j) : v j=u j := by
    apply Control.frame
    intro cmd mem
    simp only [moveCursor,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Control.plus,offset,times] <;> omega
  let v1 := Function.update v (H+234) ((d+(k+2)*n:ℕ):ℤ)
  let z := Function.update v1 (H+239) ((f+1:ℕ):ℤ)
  have p3 : BoundedPath P ⟨pc+16,v⟩ ⟨pc+17,v1⟩ 1 B :=
    registerWrite_path (b.2 0 (by change 0<4; decide)) (congrArg some vals.1)
      (rfl : ANTLocal.IntRAM.read v (imm 0)=some 0) (by simp [arithmetic]) (indirect_address vals.2.2.1)
      (boundedPath_final p2) (by change d+(k+2)*n≤B; exact dRoom)
  have vs (j : ℕ) (hj : j≤258) : v1 j=v j := Function.update_of_ne (by omega) _ _
  have v1f := (vs 239 (by decide)).trans vals.2.1
  have pa := (vs 257 (by decide)).trans vals.2.2.2
  have p4 : BoundedPath P ⟨pc+17,v1⟩ ⟨pc+18,z⟩ 1 B :=
    registerWrite_path (b.2 1 (by change 1<4; decide)) (congrArg some v1f)
      (rfl : ANTLocal.IntRAM.read v1 (imm 0)=some 0) (by simp [arithmetic]) (indirect_address pa)
      (boundedPath_final p3) (by change f+1≤B; exact fRoom)
  have zs (j : ℕ) (hj : j≤258) : z j=v j := (Function.update_of_ne (by omega : j≠H+239) _ _).trans (vs j hj)
  have cond := branch_path (b.2 2 (by change 2<4; decide)) (congrArg some ((zs 239 (by decide)).trans vals.2.1))
    (congrArg some ((zs _ (by decide)).trans ((fr 255 (.inl rfl)).trans rE))) (boundedPath_final p4)
  have l1 : (reload 0 cursorPorts).length=10 := rfl
  have l2 : (tape moveCursor).length=6 := rfl
  simp only [l1,l2,Nat.add_assoc,Nat.reduceAdd] at cond
  have tail : BoundedPath P ⟨pc+18,z⟩ ⟨if f+1=last then done_ else again,z⟩ 2 B := by
    by_cases eq : f+1=last
    · have az : (f:ℤ)+1=(last:ℤ) := by exact_mod_cast eq
      simpa [comparison,az,eq] using boundedPath_mono cond (show 1≤2 by decide)
    · have az : ¬ (f:ℤ)+1=(last:ℤ) := by exact_mod_cast eq
      have nx : BoundedPath P ⟨pc+18,z⟩ ⟨pc+19,z⟩ 1 B := by simpa [comparison,az,Nat.add_assoc] using cond
      have bk := jump_path (b.2 3 (by change 3<4; decide)) (boundedPath_final nx)
      simpa [eq] using boundedPath_trans nx bk
  refine ⟨z,boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans p3 (boundedPath_trans p4 tail))),
    (zs _ (by decide)).trans ((fr _ (.inr le_rfl)).trans head),?_,Function.update_self ..,?_⟩
  · exact (Function.update_of_ne (by omega : H+234≠H+239) _ _).trans (Function.update_self ..)
  · intro j hj left right
    exact (Function.update_of_ne right _ _).trans ((Function.update_of_ne left _ _).trans ((fr j (.inr (by omega))).trans
      (frame j (by omega) (fun mem=>by have := low _ mem; omega))))

end ANTLocal.Ch15.SEDLRowPack
