/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

abbrev cmpLeft := (217 : ℕ)
abbrev cmpRight := (218 : ℕ)
abbrev cmpCount := (219 : ℕ)

def compareWordsCode (entry equal unequal : ℕ) : Program :=
  [.branch .eq (reg cmpCount) (imm 0) equal,
    .branch .ne (ind cmpLeft) (ind cmpRight) unequal,
    .arithmetic .add (reg cmpLeft) (imm 1) (dst cmpLeft),
    .arithmetic .add (reg cmpRight) (imm 1) (dst cmpRight),
    .arithmetic .sub (reg cmpCount) (imm 1) (dst cmpCount),
    jump entry]

theorem compareWords_run (P : Program) (entry equal unequal a b count B : ℕ) (m : Memory)
    (loc : Placed P entry (compareWordsCode entry equal unequal))
    (alo : 259 ≤ a) (blo : 259 ≤ b) (aroom : a+count ≤ B) (broom : b+count ≤ B)
    (ma : m cmpLeft=(a:ℤ)) (mb : m cmpRight=(b:ℤ)) (mc : m cmpCount=(count:ℤ))
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩
      ⟨if ∀ i < count, m (a+i)=m (b+i) then equal else unequal,out⟩ (6*count+1) B ∧
      ∀ i, i < 217 ∨ 219 < i → out i=m i := by
  classical
  have guard : P.getD entry .halt=.branch .eq (reg cmpCount) (imm 0) equal :=
    loc 0 (by simp [compareWordsCode])
  induction count generalizing a b m with
  | zero =>
    have pass : BoundedPath P ⟨entry,m⟩ ⟨equal,m⟩ 1 B := by
      simpa [comparison] using branch_path guard (congrArg some mc) rfl safe
    exact ⟨m,by simpa using pass,fun _ _ => rfl⟩
  | succ count ih =>
    have check : BoundedPath P ⟨entry,m⟩ ⟨entry+1,m⟩ 1 B := by
      simpa [comparison,show (count:ℤ)+1≠0 by omega] using
        branch_path guard (congrArg some mc) rfl safe
    have loc1 : P.getD (entry+1) .halt=.branch .ne (ind cmpLeft) (ind cmpRight) unequal :=
      loc 1 (by simp [compareWordsCode])
    have verdict := branch_path loc1 (indirect_read ma) (indirect_read mb) safe
    by_cases same : m a=m b
    · have cont : BoundedPath P ⟨entry+1,m⟩ ⟨entry+2,m⟩ 1 B := by
        simpa [comparison,same,Nat.add_assoc] using verdict
      let x := Function.update m cmpLeft ((a+1:ℕ):ℤ)
      let y := Function.update x cmpRight ((b+1:ℕ):ℤ)
      let z := Function.update y cmpCount (count:ℤ)
      have pa : BoundedPath P ⟨entry+2,m⟩ ⟨entry+3,x⟩ 1 B := by
        apply registerWrite_path (loc 2 (by simp [compareWordsCode])) (x:=(a:ℤ)) (y:=1)
        · exact congrArg some ma
        · rfl
        · simp [arithmetic]
        · rfl
        · exact safe
        · rw [Int.natAbs_natCast]; omega
      have pb : BoundedPath P ⟨entry+3,x⟩ ⟨entry+4,y⟩ 1 B := by
        apply registerWrite_path (loc 3 (by simp [compareWordsCode])) (x:=(b:ℤ)) (y:=1)
        · simp [ANTLocal.IntRAM.read,x,cmpLeft,cmpRight,mb]
        · rfl
        · simp [arithmetic]
        · rfl
        · exact boundedPath_final pa
        · rw [Int.natAbs_natCast]; omega
      have pc : BoundedPath P ⟨entry+4,y⟩ ⟨entry+5,z⟩ 1 B := by
        apply registerWrite_path (loc 4 (by simp [compareWordsCode])) (x:=((count+1:ℕ):ℤ)) (y:=1)
        · simp [ANTLocal.IntRAM.read,y,x,cmpRight,cmpLeft,cmpCount,mc]
        · rfl
        · simp [arithmetic]
        · rfl
        · exact boundedPath_final pb
        · rw [Int.natAbs_natCast]; omega
      have back := jump_path (loc 5 (by simp [compareWordsCode])) (boundedPath_final pc)
      have pre := boundedPath_trans check (boundedPath_trans cont (boundedPath_trans pa
        (boundedPath_trans pb (boundedPath_trans pc back))))
      have frame (i : ℕ) (hi : i < 217 ∨ 219 < i) : z i=m i := by
        simp [z,y,x,cmpCount,cmpRight,cmpLeft, Function.update_of_ne (show i≠219 by omega),
          Function.update_of_ne (show i≠218 by omega), Function.update_of_ne (show i≠217 by omega)]
      have tailEq : (∀ i < count, z (a+1+i)=z (b+1+i)) ↔
          (∀ i < count+1, m (a+i)=m (b+i)) := by
        constructor
        · intro h i hi
          cases i with
          | zero => simpa using same
          | succ i =>
            have p := h i (by omega)
            rw [frame _ (Or.inr (by omega)),frame _ (Or.inr (by omega))] at p
            simpa only [Nat.add_assoc,Nat.add_comm 1 i] using p
        · intro h i hi
          rw [frame _ (Or.inr (by omega)),frame _ (Or.inr (by omega))]
          simpa only [Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) (by omega)
      obtain ⟨out,next,keep⟩ := ih (a+1) (b+1) z (by omega) (by omega) (by omega) (by omega)
        (by simp [z,y,x,cmpLeft,cmpRight,cmpCount]) (by simp [z,y,cmpRight,cmpCount])
        (by simp [z]) (boundedPath_final pre)
      simp only [tailEq] at next
      exact ⟨out,boundedPath_mono (boundedPath_trans pre next) (by omega),fun i hi =>
        (keep i hi).trans (frame i hi)⟩
    · have fail : BoundedPath P ⟨entry+1,m⟩ ⟨unequal,m⟩ 1 B := by
        simpa [comparison,same] using verdict
      have no : ¬ (∀ i < count+1, m (a+i)=m (b+i)) := fun h =>
        same (by simpa using h 0 (by omega))
      exact ⟨m,by rw [if_neg no];exact boundedPath_mono (boundedPath_trans check fail) (by omega),
        fun _ _ => rfl⟩


def comparisonSetupCode : Program :=
  [assign (reg 200) cmpLeft, assign (reg 203) cmpRight, assign (reg 194) cmpCount]

theorem comparisonSetup_run (P : Program) (pc a b size B : ℕ) (m : Memory)
    (loc : Placed P pc comparisonSetupCode)
    (aReady : m 200=(a:ℤ)) (bReady : m 203=(b:ℤ)) (width : m 194=(size:ℤ))
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+3,out⟩ 3 B ∧
      out cmpLeft=(a:ℤ) ∧ out cmpRight=(b:ℤ) ∧ out cmpCount=(size:ℤ) ∧
      ∀ i, i < 217 ∨ 219 < i → out i=m i := by
  let x := Function.update m cmpLeft (a:ℤ)
  let y := Function.update x cmpRight (b:ℤ)
  let out := Function.update y cmpCount (size:ℤ)
  have aSize := safe 200
  rw [aReady] at aSize
  have bSize := safe 203
  rw [bReady] at bSize
  have wSize := safe 194
  rw [width] at wSize
  have pa : BoundedPath P ⟨pc,m⟩ ⟨pc+1,x⟩ 1 B :=
    assign_path (loc 0 (by decide)) (congrArg some aReady) safe aSize
  have pb : BoundedPath P ⟨pc+1,x⟩ ⟨pc+2,y⟩ 1 B := by
    apply assign_path (loc 1 (by decide))
    · simp [ANTLocal.IntRAM.read,x,cmpLeft,bReady]
    · exact boundedPath_final pa
    · exact bSize
  have pc' : BoundedPath P ⟨pc+2,y⟩ ⟨pc+3,out⟩ 1 B := by
    apply assign_path (loc 2 (by decide))
    · simp [ANTLocal.IntRAM.read,y,x,cmpLeft,cmpRight,width]
    · exact boundedPath_final pb
    · exact wSize
  exact ⟨out,boundedPath_trans pa (boundedPath_trans pb pc'),
    by simp [out,y,x,cmpLeft,cmpRight,cmpCount],by simp [out,y,cmpRight,cmpCount],
    by simp [out],fun i hi => by simp [out,y,x,cmpLeft,cmpRight,cmpCount,
      Function.update_of_ne (show i≠217 by omega),
      Function.update_of_ne (show i≠218 by omega),Function.update_of_ne (show i≠219 by omega)]⟩

end AKS.IntProgram
