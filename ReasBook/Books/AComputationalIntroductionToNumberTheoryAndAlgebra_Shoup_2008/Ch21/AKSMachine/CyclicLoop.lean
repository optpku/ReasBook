/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicCoefficient

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.InverseMachine (registerWrite_path boundedPath_final)

def forBlock (counter limit : ℕ) (body : Block) : Block :=
  up counter (reg limit) body

structure ForSites (P : Program) (pc counter limit : ℕ) (body : Block) : Prop where
  init : P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct counter)
  guard : P.getD (pc+1) .halt = .branch .ge (reg counter) (reg limit) (pc+body.length+4)
  bodyAt : Occurs P (pc+2) body
  advance : P.getD (pc+body.length+2) .halt =
    .arithmetic .add (reg counter) (imm 1) (.direct counter)
  back : P.getD (pc+body.length+3) .halt = .branch .eq (imm 0) (imm 0) (pc+1)

theorem for_sites {P : Program} {pc counter limit : ℕ} {body : Block}
    (loc : Occurs P pc (forBlock counter limit body))
    (len : (deterministicCode (body.emit (pc+2))).length=body.length) :
    ForSites P pc counter limit body := by
  let pre : Program := [.arithmetic .add (imm 0) (imm 0) (.direct counter),
    .branch .ge (reg counter) (reg limit) (pc+body.length+4)]
  let instructions := deterministicCode (body.emit (pc+2))
  let suffix : Program := [.arithmetic .add (reg counter) (imm 1) (.direct counter),
    .branch .eq (imm 0) (imm 0) (pc+1)]
  have preLen : pre.length=2 := rfl
  have bodyLen : instructions.length=body.length := len
  have tape : deterministicCode ((forBlock counter limit body).emit pc) =
      pre ++ (instructions ++ suffix) := by
    simp [forBlock,up,blocks,seq,put,bump,ar,op,loopUntil,empty,jump,deterministicCode,
      pre,instructions,suffix,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have overall (i : ℕ) (hi : i < body.length+4) :
      P.getD (pc+i) .halt=(pre++(instructions++suffix)).getD i .halt := by
    have h := loc (⟨i,by change i<1+(body.length+1+2+0);omega⟩ : Fin (forBlock counter limit body).length)
    exact h.trans (congrArg (fun x : Program => x.getD i .halt) tape)
  have getBody (i : Fin body.length) :
      (pre++(instructions++suffix)).getD (i.val+2) .halt = instructions.getD i.val .halt := by
    simp only [List.getD_eq_getElem?_getD]
    have a : pre.length ≤ i.val+2 := by rw [preLen];omega
    have b : i.val < instructions.length := by rw [bodyLen]; exact i.isLt
    rw [List.getElem?_append_right a,preLen,Nat.add_sub_cancel,List.getElem?_append_left b]
  have getSuffix (i : ℕ) :
      (pre++(instructions++suffix)).getD (body.length+2+i) .halt = suffix.getD i .halt := by
    simp only [List.getD_eq_getElem?_getD]
    have a : pre.length≤body.length+2+i := by rw [preLen];omega
    have b : instructions.length≤body.length+2+i-2 := by rw [bodyLen];omega
    rw [List.getElem?_append_right a,preLen,List.getElem?_append_right b,bodyLen]
    rw [show body.length+2+i-2-body.length=i by omega]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact overall 0 (by omega)
  · exact overall 1 (by omega)
  · intro i
    have h := (overall (i.val+2) (by have := i.isLt;omega)).trans (getBody i)
    simpa only [Nat.add_assoc,Nat.add_comm i.val 2] using h
  · exact (overall (body.length+2) (by omega)).trans (getSuffix 0)
  · have h := (overall (body.length+2+1) (by omega)).trans (getSuffix 1)
    have come : suffix.getD 1 .halt = .branch .eq (imm 0) (imm 0) (pc+1) := rfl
    simpa only [show body.length+2+1=body.length+3 by omega,Nat.add_assoc] using h.trans come

private theorem reflexive_path {P : Program} {s : State} {B : ℕ} (bound : StoreBound B s.memory) :
    BoundedPath P s s 0 B := by
  refine ⟨0,le_rfl,rfl,?_⟩
  intro i hi z run
  obtain rfl : i=0 := by omega
  obtain rfl : s=z := Option.some.inj run
  exact bound

theorem for_run {P : Program} {pc counter limit count cost B : ℕ} {body : Block} {m : Memory}
    (sites : ForSites P pc counter limit body)
    (Inv : ℕ → Memory → Prop)
    (countRoom : count≤B)
    (initial : Inv 0 (Function.update m counter 0))
    (counterValue : ∀ i mx, Inv i mx → mx counter = (i:ℤ))
    (limitValue : ∀ i mx, Inv i mx → mx limit = (count:ℤ))
    (iteration : ∀ i < count, ∀ mx, Inv i mx → StoreBound B mx →
      ∃ my, BoundedPath P ⟨pc+2,mx⟩ ⟨pc+body.length+2,my⟩ cost B ∧
        my counter=(i:ℤ) ∧ Inv (i+1) (Function.update my counter ((i+1:ℕ):ℤ)))
    (safe : StoreBound B m) :
    ∃ final, BoundedPath P ⟨pc,m⟩ ⟨pc+body.length+4,final⟩ (count*(cost+3)+2) B ∧ Inv count final := by
  have start := registerWrite_path sites.init rfl rfl rfl rfl safe (by simp : (0:ℤ).natAbs ≤ B)
  have reach (i : ℕ) (hi : i ≤ count) :
      ∃ mx, BoundedPath P ⟨pc+1,Function.update m counter 0⟩ ⟨pc+1,mx⟩ (i*(cost+3)) B ∧
        Inv i mx := by
    induction i with
    | zero =>
      exact ⟨_,by simpa using (reflexive_path (boundedPath_final start)),initial⟩
    | succ i ih =>
      have ilt : i < count := by omega
      obtain ⟨mx,first,inv⟩ := ih (by omega)
      have bound := boundedPath_final first
      have enter : BoundedPath P ⟨pc+1,mx⟩ ⟨pc+2,mx⟩ 1 B := by
        apply unchangedStep _ bound
        rw [step,sites.guard]
        simp [ANTLocal.IntRAM.read,counterValue _ _ inv,limitValue _ _ inv,comparison,not_le_of_gt ilt]
      obtain ⟨my,work,ctr,newInv⟩ := iteration i ilt mx inv bound
      have inc := registerWrite_path sites.advance
        (show ANTLocal.IntRAM.read my (reg counter)=some (i:ℤ) from congrArg some ctr)
        rfl (by simp [arithmetic] : arithmetic .add (i:ℤ) 1=some ((i+1:ℕ):ℤ))
        rfl (boundedPath_final work)
        (by simpa only [Int.natAbs_natCast] using (show i+1≤B by omega))
      have back : BoundedPath P ⟨pc+body.length+3,Function.update my counter ((i+1:ℕ):ℤ)⟩
          ⟨pc+1,Function.update my counter ((i+1:ℕ):ℤ)⟩ 1 B := by
        apply unchangedStep _ (boundedPath_final inc)
        rw [step,sites.back]
        rfl
      refine ⟨_,?_,newInv⟩
      have combined := boundedPath_trans first (boundedPath_trans enter
        (boundedPath_trans work (boundedPath_trans inc back)))
      convert combined using 1
      simp only [Nat.add_mul,one_mul]
      omega
  obtain ⟨final,reached,inv⟩ := reach count le_rfl
  have finish : BoundedPath P ⟨pc+1,final⟩ ⟨pc+body.length+4,final⟩ 1 B := by
    apply unchangedStep _ (boundedPath_final reached)
    rw [step,sites.guard]
    simp [ANTLocal.IntRAM.read,counterValue _ _ inv,limitValue _ _ inv,comparison]
  refine ⟨final,?_,inv⟩
  convert boundedPath_trans start (boundedPath_trans reached finish) using 1 <;> omega

end AKS.IntProgram.Cyclic
