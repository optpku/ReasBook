/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedBranches
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM

abbrev firstWidth := 230
abbrev zeroBank := 234

/-- The width of the first operand is the frame length less the second width and
the five header cells. Keep both widths for a run-time smaller-operand test. -/
def mulSetup : List ControlWrite :=
  [⟨signAddress,.sub,reg sourceCursor,reg wordWidth⟩,⟨signAddress,.sub,reg signAddress,imm 3⟩,
   ⟨firstWidth,.sub,reg workWidth,reg wordWidth⟩,⟨firstWidth,.sub,reg firstWidth,imm 5⟩,
   ⟨zeroBank,.add,reg resultBank,reg workWidth⟩]

structure MulLayout (a b : ℤ) (m : Memory) : Prop extends Magnitudes a b m where
  widthA : m firstWidth=((bitLength a):ℤ)
  widthB : m wordWidth=((bitLength b):ℤ)
  zeroAddr : m zeroBank=((heapStart+3*pairLength a b:ℕ):ℤ)
  signLeft : m signA=signBit (asBool a)
  readSign : ANTLocal.IntRAM.read m (ind signAddress)=some (signBit (asBool b))

theorem mulSetup_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc (controlTape mulSetup)) (ready : UnsignedBuffers a b m)
    (safe : StoreBound B m) (room : heapStart+4*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+5,z⟩ 5 B ∧ MulLayout a b z := by
  let n := pairLength a b
  let D := serialOffset n
  let wa := bitLength a
  let wb := bitLength b
  let t := D+3+wa
  have nlen : n=5+wa+wb := by simpa only [binaryDigits_length_eq_bitLength] using pair_length a b
  have cr : m sourceCursor=((D+n+1:ℕ):ℤ) := ready.cursor
  have size : D+n+1 ≤ B := by rw [← Int.natAbs_natCast (D+n+1),← cr];exact safe _
  have sw : m wordWidth=(wb:ℤ) := by simpa only [binaryDigits_length_eq_bitLength] using ready.secondWidth
  have sv : m t=signBit (asBool b) := by simpa [t,wa,n,D,signBit,asBool,binaryDigits_length_eq_bitLength] using ready.archivedSign
  let m1 := Function.update m signAddress ((t+3:ℕ):ℤ)
  let m2 := Function.update m1 signAddress (t:ℤ)
  let m3 := Function.update m2 firstWidth ((wa+5:ℕ):ℤ)
  let m4 := Function.update m3 firstWidth (wa:ℤ)
  let z := Function.update m4 zeroBank ((heapStart+3*n:ℕ):ℤ)
  have oldN : m workWidth=(n:ℤ) := ready.ptr.width
  have n2 : m2 workWidth=(n:ℤ) := by simpa [m2,m1,signAddress,workWidth] using oldN
  have w2 : m2 wordWidth=(wb:ℤ) := by simpa [m2,m1,signAddress,wordWidth] using sw
  have n4 : m4 workWidth=(n:ℤ) := by simpa [m4,m3,firstWidth,workWidth] using n2
  have dst := ready.ptr.dest
  change m resultBank=((heapStart+2*n:ℕ):ℤ) at dst
  have d4 : m4 resultBank=((heapStart+2*n:ℕ):ℤ) := by simpa [m4,m3,m2,m1,firstWidth,resultBank,signAddress] using dst
  have tr : ControlTrace B mulSetup m z := by
    apply ControlTrace.next (c:=⟨signAddress,.sub,reg sourceCursor,reg wordWidth⟩) (m:=m)
      (x:=((D+n+1:ℕ):ℤ)) (y:=(wb:ℤ)) (z:=((t+3:ℕ):ℤ)) (congrArg some cr) (congrArg some sw)
    · simp [arithmetic,t];omega
    · change t+3 ≤ B;dsimp [t];omega
    change ControlTrace B _ m1 z
    apply ControlTrace.next (c:=⟨signAddress,.sub,reg signAddress,imm 3⟩) (m:=m1)
      (x:=((t+3:ℕ):ℤ)) (y:=3) (z:=(t:ℤ)) (by simp [ANTLocal.IntRAM.read,m1]) rfl
    · simp [arithmetic]
    · change t ≤ B;dsimp [t];omega
    change ControlTrace B _ m2 z
    apply ControlTrace.next (c:=⟨firstWidth,.sub,reg workWidth,reg wordWidth⟩) (m:=m2)
      (x:=(n:ℤ)) (y:=(wb:ℤ)) (z:=((wa+5:ℕ):ℤ)) (congrArg some n2) (congrArg some w2)
    · simp [arithmetic];omega
    · change wa+5 ≤ B;omega
    change ControlTrace B _ m3 z
    apply ControlTrace.next (c:=⟨firstWidth,.sub,reg firstWidth,imm 5⟩) (m:=m3)
      (x:=((wa+5:ℕ):ℤ)) (y:=5) (z:=(wa:ℤ)) (by simp [ANTLocal.IntRAM.read,m3]) rfl
    · simp [arithmetic]
    · change wa ≤ B;omega
    change ControlTrace B _ m4 z
    apply ControlTrace.next (c:=⟨zeroBank,.add,reg resultBank,reg workWidth⟩) (m:=m4)
      (x:=((heapStart+2*n:ℕ):ℤ)) (y:=(n:ℤ)) (z:=((heapStart+3*n:ℕ):ℤ)) (congrArg some d4) (congrArg some n4)
    · simp [arithmetic];omega
    · change heapStart+3*n ≤ B;change heapStart+4*n ≤ B at room;omega
    exact .empty _
  have frame (i : ℕ) (off : i≠signAddress ∧ i≠firstWidth ∧ i≠zeroBank) : z i=m i :=
    tr.frame i (by simp [mulSetup,off])
  refine ⟨z,controlTape_run _ _ _ _ _ _ loc tr safe,⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (frame _ (by decide)).trans ready.ptr.left
  · exact (frame _ (by decide)).trans ready.ptr.right
  · exact (frame _ (by decide)).trans ready.ptr.width
  · exact (frame _ (by decide)).trans ready.ptr.dest
  · exact ready.first.transport fun _ _ => frame _ (by dsimp [heapStart,signAddress,firstWidth,zeroBank];omega)
  · exact ready.second.transport fun _ _ => frame _ (by dsimp [heapStart,signAddress,firstWidth,zeroBank];omega)
  · simp [z,m4,zeroBank,firstWidth,wa]
  · exact (frame _ (by decide)).trans sw
  · simp [z,n]
  · exact (frame _ (by decide)).trans (by simpa [signBit,asBool] using ready.signLeft)
  · have adr : z signAddress=(t:ℤ) := by simp [z,m4,m3,m2,zeroBank,firstWidth,signAddress]
    have val := (frame t (by dsimp [t,D,serialOffset,signAddress,firstWidth,zeroBank];omega)).trans sv
    simp [ANTLocal.IntRAM.read,adr,val]

end Ch3.SignedArithmetic
