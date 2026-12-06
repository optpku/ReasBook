/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_PrintLayout
@[expose] public section
namespace Ch3.SignedArithmetic
open ANT.Ch4 ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision ANT.Ch4.SignedTrace
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication ANT.Ch4.InverseMachine
open CRT.BinaryMerge CRT.BitRAM

private theorem pairAccurate (s t : Bool) : accurate (writePair s t) := by
  cases s <;> cases t <;> intro e <;> rfl

def printForQuotientSign (s : Bool) :=
  twoWay .eq (reg signB) (imm 1) (writePair s false) (writePair s true)

def printBySigns := twoWay .eq (reg signA) (reg signB)
  (printForQuotientSign true) (printForQuotientSign false)

def outputDivision := seq (controlTape printWrites) printBySigns

theorem outputDivision_accurate : accurate outputDivision :=
  accurate_seq (fun _ => rfl) (accurate_twoWay
    (accurate_twoWay (pairAccurate _ _) (pairAccurate _ _))
    (accurate_twoWay (pairAccurate _ _) (pairAccurate _ _)))

private theorem signed_trace_value (neg : Bool) (n : ℕ) :
    signedValue neg false n=signed neg n := by cases neg <;> rfl

private theorem printOneSign (P : Program) (pc n q r qb rb B : ℕ) (m : Memory) (sa sb s : Bool)
    (loc : Occurs P pc (printForQuotientSign s)) (v : PairReady m n q r qb rb sa sb)
    (loq : 109 ≤ qb) (lor : 109 ≤ rb) (qroom : qb+n ≤ divBank n 16) (rroom : rb+n ≤ divBank n 16)
    (qfit : q.size+2 ≤ n) (rfit : r.size+2 ≤ n) (safe : BoundedMemory m B)
    (room : divBank n 16+2*n+8 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+(printForQuotientSign s).length,out⟩ (102+35*n) B ∧
      outputMatches out [signed s q,signed sb r] := by
  have go (entry : ℕ) (loc' : Occurs P entry (writePair s sb)) :=
    writePair_run P entry (divBank n 16) 0 qb rb n q r B m s sb loc' v.buf
      (by unfold divBank;omega) loq lor qroom rroom qfit rfit v.first v.second
      v.width v.baseSign safe room
  rw [show 102+35*n=(100+35*n)+2 by omega]
  apply twoWay_run P pc B _ m .eq (reg signB) (imm 1) (signBit sb) 1
    (writePair s false) (writePair s true) _ loc (pairAccurate _ _) (congrArg some v.rightSign) rfl safe
  · intro test entry whereat
    have f : sb=false := by cases sb <;> simp_all [signBit,comparison]
    subst sb
    obtain ⟨out,path,data⟩ := go entry whereat
    exact ⟨out,path,by simpa only [signed_trace_value] using data⟩
  · intro test entry whereat
    have f : sb=true := by cases sb <;> simp_all [signBit,comparison]
    subst sb
    obtain ⟨out,path,data⟩ := go entry whereat
    exact ⟨out,path,by simpa only [signed_trace_value] using data⟩

theorem outputDivision_run (P : Program) (pc n q r qb rb B : ℕ) (m : Memory) (sa sb : Bool)
    (loc : Occurs P pc outputDivision) (width : m workWidth=(n:ℤ))
    (qa : m resultBank=(qb:ℤ)) (ra : m 221=(rb:ℤ))
    (valQ : NaturalWord m qb n q) (valR : NaturalWord m rb n r)
    (loq : 109 ≤ qb) (lor : 109 ≤ rb) (qroom : qb+n ≤ divBank n 16) (rroom : rb+n ≤ divBank n 16)
    (qfit : q.size+2 ≤ n) (rfit : r.size+2 ≤ n)
    (leftSign : m signA=signBit sa) (rightSign : m signB=signBit sb)
    (safe : BoundedMemory m B) (room : divBank n 16+2*n+8 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+outputDivision.length,out⟩ (113+35*n) B ∧
      outputMatches out [signed (sa != sb) q,signed sb r] := by
  obtain ⟨pre,body⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq (a:=controlTape printWrites) loc rfl
  obtain ⟨u,first,v⟩ := print_layout_run P pc n q r qb rb B m sa sb pre width qa ra valQ valR loq lor
    leftSign rightSign safe (by omega)
  let done (z:Memory) := outputMatches z [signed (sa != sb) q,signed sb r]
  have step := twoWay_run P (pc+9) B (102+35*n) u .eq (reg signA) (reg signB)
    (signBit sa) (signBit sb) (printForQuotientSign true) (printForQuotientSign false) done body
      (accurate_twoWay (pairAccurate _ _) (pairAccurate _ _)) (congrArg some v.leftSign)
      (congrArg some v.rightSign) first.output
  have branch (b:Bool) (h:b=(sa != sb)) (entry:ℕ) (code : Occurs P entry (printForQuotientSign b)) :
      ∃ z, BoundedPath P ⟨entry,u⟩ ⟨entry+(printForQuotientSign b).length,z⟩ (102+35*n) B ∧ done z := by
    subst b
    exact printOneSign P entry n q r qb rb B u sa sb _ code v loq lor qroom rroom qfit rfit first.output room
  obtain ⟨out,next,data⟩ := step
    (fun cmp => branch true (by cases sa <;> cases sb <;> simp_all [signBit,comparison]))
    (fun cmp => branch false (by cases sa <;> cases sb <;> simp_all [signBit,comparison]))
  refine ⟨out,?_,data⟩
  change BoundedPath P ⟨pc,m⟩ ⟨pc+(9+printBySigns.length),out⟩ (113+35*n) B
  simpa only [printBySigns,Nat.add_assoc] using (first.trans next).widen
    (show 9+((102+35*n)+2)≤113+35*n by omega)
end Ch3.SignedArithmetic
end
