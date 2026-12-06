/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedBranches
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BinaryMerge CRT.SerialIO CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

def arithmeticBody (sub : Bool) :=
  twoWay .eq (reg signA) (imm 1) (signBody sub false) (signBody sub true)

def addSubBlock (sub : Bool) :=
  seq bootPair (seq (controlTape pointerWrites) (seq pairBlock (seq (controlTape loadSignWrites) (arithmeticBody sub))))

theorem addSub_accurate (sub : Bool) : accurate (addSubBlock sub) :=
  accurate_seq (fun _ => rfl) (accurate_seq (fun _ => rfl)
    (accurate_seq (fun _ => rfl) (accurate_seq (fun _ => rfl)
      (accurate_twoWay (signBody_accurate sub false) (signBody_accurate sub true)))))

private theorem body_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory) (sub : Bool)
    (loc : Occurs P pc (arithmeticBody sub)) (ready : Operands a b m)
    (safe : StoreBound B m) (room : heapStart+3*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+(arithmeticBody sub).length,z⟩ (35+41*pairLength a b) B ∧
      outputMatches z [binaryValue sub a b] := by
  have firstVal : m signA=signBit (asBool a) := by simpa [signBit,asBool] using ready.firstSign
  rw [show 35+41*pairLength a b=(33+41*pairLength a b)+2 by omega]
  apply twoWay_run P pc B _ m .eq (reg signA) (imm 1) (signBit (asBool a)) 1
    (signBody sub false) (signBody sub true) (fun z => outputMatches z [binaryValue sub a b])
    loc (signBody_accurate sub false) (congrArg some firstVal) rfl safe
  · intro guard e site
    have s : asBool a=false := by cases h : asBool a <;> simp_all [signBit,comparison]
    obtain ⟨z,p,ok⟩ := signBody_run P e B a b m sub (by rwa [s]) ready safe room
    exact ⟨z,by simpa only [s] using p,ok⟩
  · intro guard e site
    have s : asBool a=true := by cases h : asBool a <;> simp_all [signBit,comparison]
    obtain ⟨z,p,ok⟩ := signBody_run P e B a b m sub (by rwa [s]) ready safe room
    exact ⟨z,by simpa only [s] using p,ok⟩

/-- One machine for each operation, with no input-dependent program construction.
All times are charged and all intermediate memories are bounded. -/
theorem addSubBlock_run (P : Program) (pc B : ℕ) (a b : ℤ) (sub : Bool)
    (loc : Occurs P pc (addSubBlock sub))
    (room : serialOffset (pairLength a b)+pairLength a b+1 ≤ B) :
    ∃ z, BoundedPath P ⟨pc,inputMemory [a,b]⟩ ⟨pc+(addSubBlock sub).length,z⟩
      (200*(pairLength a b+1)) B ∧ outputMatches z [if sub then a-b else a+b] := by
  let n := pairLength a b
  have heap : heapStart+3*n ≤ B := by change serialOffset n+n+1 ≤ B at room; dsimp [heapStart,serialOffset] at *; omega
  obtain ⟨boot,rest⟩ := occurs_seq (a:=bootPair) loc rfl
  obtain ⟨prepare,rest⟩ := occurs_seq (a:=controlTape pointerWrites) rest rfl
  obtain ⟨readBoth,rest⟩ := occurs_seq (a:=pairBlock) rest rfl
  obtain ⟨signs,body⟩ := occurs_seq (a:=controlTape loadSignWrites) rest rfl
  obtain ⟨u,bp,input,first⟩ := bootPair_run P pc B a b boot room
  obtain ⟨v,pp,live,ptrs,sa⟩ := pointers_run P (pc+60) B u [a,b] prepare (bound_at_end bp) input
    (by change heapStart+2*n ≤ B;omega)
  obtain ⟨w,rp,data⟩ := readPrepared_run P (pc+60+4) B a b v readBoth live (bound_at_end pp) ptrs (sa.trans first)
  obtain ⟨j,sp,ready⟩ := loadSigns_run P (pc+60+4+23) B a b w signs data (bound_at_end rp)
  obtain ⟨z,op,answer⟩ := body_run P (pc+60+4+23+4) B a b j sub body ready (bound_at_end sp) heap
  have full := boundedPath_trans bp (boundedPath_trans pp (boundedPath_trans rp (boundedPath_trans sp op)))
  have eq : pc+(addSubBlock sub).length=pc+60+4+23+4+(arithmeticBody sub).length := by
    change pc+(60+(4+(23+(4+_))))=_
    omega
  rw [eq]
  refine ⟨z,boundedPath_mono full ?_,answer⟩
  have bound := bootTicks_linear [a,b]
  change bootTicks [a,b] ≤ 14*n+17 at bound
  have lens := pair_length a b
  change n = _ at lens
  change bootTicks _+3+(4+(6*_+6*_+13+(4+(35+41*n)))) ≤ 200*(n+1)
  omega
end Ch3.SignedArithmetic
