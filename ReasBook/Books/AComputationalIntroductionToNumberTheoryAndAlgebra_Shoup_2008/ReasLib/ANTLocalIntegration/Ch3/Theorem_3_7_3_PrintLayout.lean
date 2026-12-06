/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_WritePair
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivLayout
@[expose] public section
namespace Ch3.SignedArithmetic
open ANT.Ch4 ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision ANT.Ch4.SignedTrace
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication ANT.Ch4.InverseMachine
open CRT.BinaryMerge CRT.BitRAM

def printWrites : List ControlWrite :=
  [⟨traceStart,.mul,reg workWidth,imm 16⟩,⟨traceStart,.add,reg traceStart,imm 259⟩,
   .copy traceCursor traceStart,.literal traceCount 0,.literal traceInitialWidth 0,
   .copy 83 resultBank,.copy 84 221,.copy coeffWidth workWidth,.literal coeffSign 0]

structure PairReady (m : Memory) (n q r qb rb : ℕ) (sa sb : Bool) : Prop where
  buf : TraceBuffer m (divBank n 16) 0 []
  first : InverseWord m 83 qb n (q:ℤ)
  second : InverseWord m 84 rb n (r:ℤ)
  width : m coeffWidth=(n:ℤ)
  baseSign : m coeffSign=0
  leftSign : m signA=signBit sa
  rightSign : m signB=signBit sb

theorem print_layout_run (P : Program) (pc n q r qb rb B : ℕ) (m : Memory) (sa sb : Bool)
    (loc : Occurs P pc (controlTape printWrites)) (w : m workWidth=(n:ℤ))
    (qa : m resultBank=(qb:ℤ)) (ra : m 221=(rb:ℤ))
    (valQ : NaturalWord m qb n q) (valR : NaturalWord m rb n r)
    (bq : 109≤qb) (br : 109≤rb) (signQ : m signA=signBit sa) (signR : m signB=signBit sb)
    (safe : BoundedMemory m B) (room : divBank n 16≤B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+9,z⟩ 9 B ∧ PairReady z n q r qb rb sa sb := by
  let base:=divBank n 16
  let s1 := Function.update m traceStart ((n*16:ℕ):ℤ)
  let s2 := Function.update s1 traceStart (base:ℤ)
  let s3 := Function.update s2 traceCursor (base:ℤ)
  let s4 := Function.update s3 traceCount (0:ℤ)
  let s5 := Function.update s4 traceInitialWidth (0:ℤ)
  let s6 := Function.update s5 83 (qb:ℤ)
  let s7 := Function.update s6 84 (rb:ℤ)
  let s8 := Function.update s7 coeffWidth (n:ℤ)
  let s9 := Function.update s8 coeffSign (0:ℤ)
  have tr : ControlTrace B printWrites m s9 := by
    apply ControlTrace.next (c:=⟨traceStart,.mul,reg workWidth,imm 16⟩) (x:=(n:ℤ)) (y:=16)
      (z:=((n*16:ℕ):ℤ)) (congrArg some w) rfl
    · simp [arithmetic,ControlWrite.copy]
    · change n*16≤B; dsimp [divBank] at room; omega
    change ControlTrace B _ s1 s9
    apply ControlTrace.next (c:=⟨traceStart,.add,reg traceStart,imm 259⟩) (x:=((n*16:ℕ):ℤ)) (y:=259)
      (z:=(base:ℤ)) (by simp [ANTLocal.IntRAM.read,s1]) rfl
    · simp [arithmetic,base,divBank];omega
    · exact room
    change ControlTrace B _ s2 s9
    apply ControlTrace.next (c:=ControlWrite.copy traceCursor traceStart) (x:=(base:ℤ)) (y:=0) (z:=(base:ℤ))
    · simp [ControlWrite.copy,ANTLocal.IntRAM.read,s2,s1,traceStart,traceCursor,traceCount,traceInitialWidth,coeffSign,coeffWidth,resultBank,workWidth,w,qa,ra] at w qa ra ⊢ <;> assumption
    · rfl
    · simp [arithmetic,ControlWrite.copy]
    · exact room
    change ControlTrace B _ s3 s9
    apply ControlTrace.literal (z:=0) (by simp)
    change ControlTrace B _ s4 s9
    apply ControlTrace.literal (z:=0) (by simp)
    change ControlTrace B _ s5 s9
    apply ControlTrace.next (c:=ControlWrite.copy 83 resultBank) (x:=(qb:ℤ)) (y:=0) (z:=(qb:ℤ))
    · simp [ControlWrite.copy,ANTLocal.IntRAM.read,s5,s4,s3,s2,s1,traceStart,traceCursor,traceCount,traceInitialWidth,coeffSign,coeffWidth,resultBank,workWidth,w,qa,ra] at w qa ra ⊢ <;> assumption
    · rfl
    · simp [arithmetic,ControlWrite.copy]
    · have h:=safe resultBank;rw [qa] at h;exact h
    change ControlTrace B _ s6 s9
    apply ControlTrace.next (c:=ControlWrite.copy 84 221) (x:=(rb:ℤ)) (y:=0) (z:=(rb:ℤ))
    · simp [ControlWrite.copy,ANTLocal.IntRAM.read,s6,s5,s4,s3,s2,s1,traceStart,traceCursor,traceCount,traceInitialWidth,coeffSign,coeffWidth,resultBank,workWidth,w,qa,ra] at w qa ra ⊢ <;> assumption
    · rfl
    · simp [arithmetic,ControlWrite.copy]
    · have h:=safe 221;rw [ra] at h;exact h
    change ControlTrace B _ s7 s9
    apply ControlTrace.next (c:=ControlWrite.copy coeffWidth workWidth) (x:=(n:ℤ)) (y:=0) (z:=(n:ℤ))
    · simp [ControlWrite.copy,ANTLocal.IntRAM.read,s7,s6,s5,s4,s3,s2,s1,traceStart,traceCursor,traceCount,traceInitialWidth,coeffSign,coeffWidth,resultBank,workWidth,w,qa,ra] at w qa ra ⊢ <;> assumption
    · rfl
    · simp [arithmetic,ControlWrite.copy]
    · have h:=safe workWidth;rw [w] at h;exact h
    change ControlTrace B _ s8 s9
    apply ControlTrace.literal (z:=0) (by simp)
    exact .empty _
  have frame (i : ℕ) (hi : 109 ≤ i) : s9 i=m i := by
    apply tr.frame
    simp [printWrites,ControlWrite.literal,ControlWrite.copy,traceStart,traceCursor,traceCount,
      traceInitialWidth,coeffWidth,coeffSign];omega
  have nv {i x : ℕ} (large : 109 ≤ i) (orig : NaturalWord m i n x) : NaturalWord s9 i n x :=
    ⟨orig.fits,fun j hj => (frame _ (by omega)).trans (orig.digits j hj)⟩
  refine ⟨s9,controlTape_run _ _ _ _ _ _ loc tr safe,⟨?_,⟨?_,(nv bq valQ).binary,(nv bq valQ).value⟩,
    ⟨?_,(nv br valR).binary,(nv br valR).value⟩,?_,?_,(frame _ (by decide)).trans signQ,
    (frame _ (by decide)).trans signR⟩⟩
  all_goals first | constructor | skip
  all_goals simp [s9,s8,s7,s6,s5,s4,s3,s2,s1,traceStart,traceCursor,traceCount,
    traceInitialWidth,coeffWidth,coeffSign,base]
end Ch3.SignedArithmetic
end
