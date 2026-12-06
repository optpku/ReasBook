/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedLeaf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_Borrow
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.TwoSquaresMachine.Multiplication
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

/-- Isolate mixed-sign processing. The actual final borrow selects the order of subtraction. -/
def differenceBlock (neg : Bool) :=
  seq (combine true operandA operandB resultBank)
    (twoWay .eq (reg carry) (imm 1) (arithmeticLeaf false true neg) (arithmeticLeaf true true (!neg)))

theorem difference_accurate (neg : Bool) : accurate (differenceBlock neg) :=
  accurate_seq (fun _ => rfl) (accurate_twoWay (leaf_accurate _ _ _) (leaf_accurate _ _ _))

theorem difference_run (P : Program) (pc B : ℕ) (m : Memory) (a b : ℤ) (neg : Bool)
    (loc : Occurs P pc (differenceBlock neg)) (ready : Operands a b m)
    (safe : StoreBound B m) (room : heapStart+3*pairLength a b ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+(differenceBlock neg).length,out⟩ (31+41*pairLength a b) B ∧
      outputMatches out [signed neg a.natAbs - signed neg b.natAbs] := by
  let n := pairLength a b
  let d := heapStart+2*n
  have gd : 259 ≤ d := by dsimp [d,heapStart];omega
  have gr : 259 ≤ heapStart+n := by dsimp [heapStart];omega
  change heapStart+3*n ≤ B at room
  obtain ⟨first,second⟩ := occurs_seq (a:=combine true operandA operandB resultBank) loc rfl
  obtain ⟨u,p,flag,_,frame⟩ := borrow_run P pc heapStart (heapStart+n) d n _ _ B m first (by decide)
    gr gd ready.ptrs.left ready.ptrs.right ready.ptrs.dest ready.activeWidth
    (.inr (.inl (by dsimp [d];omega))) (.inr (.inl (by dsimp [d];omega))) ready.left ready.right safe
    (by omega) (by omega) (by dsimp [d];omega)
  have saved (j : ℕ) (hi : 128 ≤ j) (lo : j < d) := frame j hi (.inl lo)
  have mags : Magnitudes a b u := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    · exact (saved _ (by decide) (by dsimp [operandA,d,heapStart];omega)).trans ready.ptrs.left
    · exact (saved _ (by decide) (by dsimp [operandB,d,heapStart];omega)).trans ready.ptrs.right
    · exact (saved _ (by decide) (by dsimp [workWidth,d,heapStart];omega)).trans ready.ptrs.width
    · exact (saved _ (by decide) (by dsimp [resultBank,d,heapStart];omega)).trans ready.ptrs.dest
    · exact ready.left.transport fun i hi => saved _ (by dsimp [heapStart];omega) (by change i < n at hi;dsimp [d];omega)
    · exact ready.right.transport fun i hi => saved _ (by dsimp [heapStart];omega) (by change i < n at hi;dsimp [d];omega)
  let clock := 26+26*n
  have casesRun := twoWay_run P (pc+17) B clock u .eq (reg carry) (imm 1)
    (if a.natAbs < b.natAbs then 1 else 0) 1 (arithmeticLeaf false true neg) (arithmeticLeaf true true (!neg))
    (fun z => outputMatches z [signed neg a.natAbs-signed neg b.natAbs])
    second (leaf_accurate _ _ _) (congrArg some flag) rfl (bound_at_end p)
  obtain ⟨z,q,h⟩ := casesRun (by
    intro guard e present
    have order : b.natAbs ≤ a.natAbs := by by_contra! h;simp [comparison,h] at guard
    obtain ⟨v,act,ok⟩ := arithmeticLeaf_run P e B u a b false true neg present mags (fun _ => order)
      (bound_at_end p) room
    have eq : signed neg (magnitudeResult false true a b)=signed neg a.natAbs-signed neg b.natAbs := by
      cases neg <;> simp [signed,magnitudeResult,Int.natCast_sub order] <;> ring
    exact ⟨v,act,by rw [←eq];exact ok⟩) (by
    intro guard e present
    have order : a.natAbs ≤ b.natAbs := by by_contra! h;simp [comparison,not_lt.mpr h.le] at guard
    obtain ⟨v,act,ok⟩ := arithmeticLeaf_run P e B u a b true true (!neg) present mags (fun _ => order)
      (bound_at_end p) room
    have eq : signed (!neg) (magnitudeResult true true a b)=signed neg a.natAbs-signed neg b.natAbs := by
      cases neg <;> simp [signed,magnitudeResult,Int.natCast_sub order] <;> ring
    exact ⟨v,act,by rw [←eq];exact ok⟩)
  have spanEq : pc+(differenceBlock neg).length = (pc+17)+(twoWay .eq (reg carry) (imm 1) (arithmeticLeaf false true neg) (arithmeticLeaf true true (!neg))).length := by
    change pc+(17+_)=(pc+17)+_;omega
  rw [spanEq]
  exact ⟨z,boundedPath_mono (boundedPath_trans p q) (by dsimp [clock,n];omega),h⟩

def signBit (s : Bool) : ℤ := if s then 1 else 0
def asBool (a : ℤ) : Bool := decide (a<0)

theorem signed_value (a : ℤ) : signed (asBool a) a.natAbs=a := by
  cases a with
  | ofNat n => simp [signed,asBool]
  | negSucc n => simp [signed,asBool];omega

def binaryValue (sub : Bool) (a b : ℤ) := if sub then a-b else a+b

private theorem bySign (sub u v : Bool) (x y : ℕ) :
    binaryValue sub (signed u x) (signed v y) =
      if v=(u != sub) then signed u (x+y) else signed u x - signed u y := by
  cases sub <;> cases u <;> cases v <;> simp [binaryValue,signed] <;> ring

def signBody (op neg : Bool) :=
  twoWay .eq (reg signB) (imm (signBit (neg != op))) (differenceBlock neg) (arithmeticLeaf false false neg)

theorem signBody_accurate (op neg : Bool) : accurate (signBody op neg) :=
  accurate_twoWay (difference_accurate neg) (leaf_accurate _ _ _)

theorem signBody_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory) (op : Bool)
    (loc : Occurs P pc (signBody op (asBool a))) (ready : Operands a b m)
    (safe : StoreBound B m) (room : heapStart+3*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+(signBody op (asBool a)).length,z⟩ (33+41*pairLength a b) B ∧
      outputMatches z [binaryValue op a b] := by
  let na := asBool a
  let nb := asBool b
  have secondVal : m signB=signBit nb := by simpa [signBit,nb,asBool] using ready.secondSign
  have formula := bySign op na nb a.natAbs b.natAbs
  rw [show signed na a.natAbs=a from signed_value a,show signed nb b.natAbs=b from signed_value b] at formula
  rw [show 33+41*pairLength a b=(31+41*pairLength a b)+2 by omega]
  refine twoWay_run P pc B (31+41*pairLength a b) m .eq (reg signB) (imm (signBit (na != op)))
    (signBit nb) (signBit (na != op)) (differenceBlock na) (arithmeticLeaf false false na)
    (fun z => outputMatches z [binaryValue op a b]) loc (difference_accurate na)
    (congrArg some secondVal) rfl safe ?_ ?_
  · intro guard e site
    have apart : nb≠(na != op) := by intro he;rw [he] at guard;simp [comparison] at guard
    obtain ⟨z,p,h⟩ := difference_run P e B m a b na site ready safe room
    rw [formula,if_neg apart]
    exact ⟨z,p,by simpa [na,signed_value] using h⟩
  · intro guard e site
    have same : nb=(na != op) := by
      cases ht : (na != op) <;> cases hb : nb <;> simp_all [comparison,signBit]
    obtain ⟨z,p,h⟩ := arithmeticLeaf_run P e B m a b false false na site ready.mags (by simp) safe room
    rw [formula,if_pos same]
    exact ⟨z,boundedPath_mono p (by omega),h⟩
end Ch3.SignedArithmetic
