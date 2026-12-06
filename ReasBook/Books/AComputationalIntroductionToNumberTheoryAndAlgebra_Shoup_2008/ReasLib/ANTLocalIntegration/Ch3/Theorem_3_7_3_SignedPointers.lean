/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedOutput
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO CRT.BinaryMerge

abbrev operandA := 210
abbrev operandB := 211
abbrev workWidth := 220
abbrev resultBank := 222
abbrev heapStart := 300

/-- Consecutive, disjoint work banks, each as long as the entire input frame. -/
def pointerWrites : List ControlWrite :=
  [.literal operandA heapStart, ⟨operandB,.add,reg sourceSize,imm heapStart⟩,
   ⟨resultBank,.add,reg operandB,reg sourceSize⟩,.copy workWidth sourceSize]

structure PairPointers (m : Memory) (n : ℕ) : Prop where
  left : m operandA=(heapStart:ℤ)
  right : m operandB=((heapStart+n:ℕ):ℤ)
  width : m workWidth=(n:ℤ)
  dest : m resultBank=((heapStart+2*n:ℕ):ℤ)

theorem pointers_run (P : Program) (pc B : ℕ) (m : Memory) (xs : List ℤ)
    (loc : Occurs P pc (controlTape pointerWrites)) (safe : StoreBound B m)
    (live : InputReady xs m) (room : heapStart+2*(serialize xs).length≤B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+4,z⟩ 4 B ∧ InputReady xs z ∧
      PairPointers z (serialize xs).length ∧ z 219=m 219 := by
  let n := (serialize xs).length
  change heapStart+2*n≤B at room
  let a := Function.update m operandA (heapStart:ℤ)
  let b := Function.update a operandB ((heapStart+n:ℕ):ℤ)
  let d := Function.update b resultBank ((heapStart+2*n:ℕ):ℤ)
  let z := Function.update d workWidth (n:ℤ)
  have aN : a sourceSize=(n:ℤ) := by simpa [a,sourceSize,operandA,n] using live.size
  have bN : b sourceSize=(n:ℤ) := by simpa [b,sourceSize,operandB] using aN
  have dN : d sourceSize=(n:ℤ) := by simpa [d,sourceSize,resultBank] using bN
  have h : ControlTrace B pointerWrites m z := by
    apply ControlTrace.literal (by change heapStart≤B;omega)
    change ControlTrace B _ a z
    apply ControlTrace.next (c:=⟨operandB,.add,reg sourceSize,imm heapStart⟩) (m:=a) (x:=(n:ℤ)) (y:=(heapStart:ℤ)) (z:=((heapStart+n:ℕ):ℤ)) (congrArg some aN) rfl
    · simp [arithmetic,add_comm]
    · change heapStart+n≤B;omega
    change ControlTrace B _ b z
    apply ControlTrace.next (c:=⟨resultBank,.add,reg operandB,reg sourceSize⟩) (m:=b) (x:=((heapStart+n:ℕ):ℤ)) (y:=(n:ℤ)) (z:=((heapStart+2*n:ℕ):ℤ))
      (by simp [ANTLocal.IntRAM.read,b]) (congrArg some bN)
    · simp [arithmetic];omega
    · change heapStart+2*n≤B;exact room
    change ControlTrace B _ d z
    apply ControlTrace.next (c:=ControlWrite.copy workWidth sourceSize) (m:=d) (x:=(n:ℤ)) (y:=0) (z:=(n:ℤ)) (congrArg some dN) rfl (by simp [ControlWrite.copy,arithmetic])
    · change n≤B;omega
    exact .empty _
  have frame (i : ℕ) (off : i≠210 ∧ i≠211 ∧ i≠220 ∧ i≠222) : z i=m i :=
    h.frame i (by simp [pointerWrites,ControlWrite.copy,ControlWrite.literal,operandA,operandB,workWidth,resultBank,off])
  refine ⟨z,controlTape_run P pc B pointerWrites m z loc h safe,⟨?_,?_,?_,?_,?_⟩,?_,frame 219 (by decide)⟩
  · rw [frame _ (by decide)];exact live.cursor
  · rw [frame _ (by decide)];exact live.finish
  · rw [frame _ (by decide)];exact live.size
  · intro i lo hi
    rw [frame _ (by dsimp [serialOffset];omega)]
    exact live.image i lo hi
  · intro i lo hi
    rw [frame _ (by omega)]
    exact live.zeroHeap i lo hi
  · constructor <;> simp [z,d,b,a,operandA,operandB,workWidth,resultBank,n]

end Ch3.SignedArithmetic
