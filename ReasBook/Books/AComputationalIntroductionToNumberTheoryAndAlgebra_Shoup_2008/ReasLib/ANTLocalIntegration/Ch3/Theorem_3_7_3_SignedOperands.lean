/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedPair
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM

abbrev signB := 218
abbrev signAddress := 223
def loadSignWrites : List ControlWrite :=
  [⟨signAddress,.sub,reg sourceCursor,reg wordWidth⟩,⟨signAddress,.sub,reg signAddress,imm 3⟩,
   ⟨signB,.add,ind signAddress,imm 0⟩,.copy span workWidth]

structure Operands (a b : ℤ) (m : Memory) : Prop where
  ptrs : PairPointers m (pairLength a b)
  left : NaturalWord m heapStart (pairLength a b) a.natAbs
  right : NaturalWord m (heapStart+pairLength a b) (pairLength a b) b.natAbs
  firstSign : m signA=if a<0 then 1 else 0
  secondSign : m signB=if b<0 then 1 else 0
  activeWidth : m span=((pairLength a b):ℤ)

theorem loadSigns_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc (controlTape loadSignWrites)) (ready : UnsignedBuffers a b m)
    (safe : StoreBound B m) : ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+4,z⟩ 4 B ∧ Operands a b z := by
  let n := pairLength a b
  let D := serialOffset n
  let wa := (binaryDigits a.natAbs).length
  let wb := (binaryDigits b.natAbs).length
  let t := D+3+wa
  let bit : ℤ := if b<0 then 1 else 0
  have nlen : n=5+wa+wb := pair_length a b
  have cr : m sourceCursor=((D+n+1:ℕ):ℤ) := ready.cursor
  have size : D+n+1 ≤ B := by rw [← Int.natAbs_natCast (D+n+1),← cr];exact safe _
  have sb : m t=bit := ready.archivedSign
  let u := Function.update m signAddress ((t+3:ℕ):ℤ)
  let v := Function.update u signAddress (t:ℤ)
  let w := Function.update v signB bit
  let z := Function.update w span (n:ℤ)
  have value : v t=bit := by
    have different : t≠signAddress := by dsimp [t,D,serialOffset,signAddress];omega
    simpa [v,u,Function.update_of_ne different] using sb
  have tr : ControlTrace B loadSignWrites m z := by
    apply ControlTrace.next (c:=⟨signAddress,.sub,reg sourceCursor,reg wordWidth⟩) (m:=m)
      (x:=((D+n+1:ℕ):ℤ)) (y:=(wb:ℤ)) (z:=((t+3:ℕ):ℤ)) (congrArg some cr) (congrArg some ready.secondWidth)
    · simp [arithmetic,t];omega
    · change t+3 ≤ B;dsimp [t];omega
    change ControlTrace B _ u z
    apply ControlTrace.next (c:=⟨signAddress,.sub,reg signAddress,imm 3⟩) (m:=u)
      (x:=((t+3:ℕ):ℤ)) (y:=3) (z:=(t:ℤ)) (by simp [ANTLocal.IntRAM.read,u]) rfl
    · simp [arithmetic]
    · change t ≤ B;dsimp [t];omega
    change ControlTrace B _ v z
    apply ControlTrace.next (c:=⟨signB,.add,ind signAddress,imm 0⟩) (m:=v)
      (x:=bit) (y:=0) (z:=bit) (by simp [ANTLocal.IntRAM.read,v,value]) rfl
    · simp [arithmetic]
    · exact sb ▸ safe t
    change ControlTrace B _ w z
    have wid : w workWidth=(n:ℤ) := by simpa [w,v,u,signB,signAddress,workWidth,n] using ready.ptr.width
    apply ControlTrace.next (c:=ControlWrite.copy span workWidth) (m:=w) (x:=(n:ℤ)) (y:=0) (z:=(n:ℤ))
      (congrArg some wid) rfl (by simp [ControlWrite.copy,arithmetic]) (by change n ≤ B;omega)
    exact .empty _
  have frame (i : ℕ) (off : i≠signAddress ∧ i≠signB ∧ i≠span) : z i=m i :=
    tr.frame i (by simp [loadSignWrites,ControlWrite.copy,off])
  refine ⟨z,controlTape_run _ _ _ _ _ _ loc tr safe,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (frame _ (by decide)).trans ready.ptr.left
  · exact (frame _ (by decide)).trans ready.ptr.right
  · exact (frame _ (by decide)).trans ready.ptr.width
  · exact (frame _ (by decide)).trans ready.ptr.dest
  · exact ready.first.transport fun _ _ => frame _ (by dsimp [heapStart,signAddress,signB,span];omega)
  · exact ready.second.transport fun _ _ => frame _ (by dsimp [heapStart,signAddress,signB,span];omega)
  · exact (frame _ (by decide)).trans ready.signLeft
  · simp [z,w,signB,span,bit]
  · simp [z,n]
end Ch3.SignedArithmetic
