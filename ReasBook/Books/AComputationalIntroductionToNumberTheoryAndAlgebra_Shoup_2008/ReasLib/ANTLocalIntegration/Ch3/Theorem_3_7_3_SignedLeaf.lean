/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedOperands
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_Choice
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.TwoSquaresMachine.Multiplication
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

def arithmeticPorts (rev : Bool) : AddPorts :=
  ⟨if rev then operandB else operandA, if rev then operandA else operandB,resultBank,workWidth⟩

def arithmeticLeaf (rev sub neg : Bool) :=
  seq (stagedCombine (arithmeticPorts rev) sub) (signedOutput resultBank workWidth neg)

theorem leaf_accurate (rev sub neg : Bool) : accurate (arithmeticLeaf rev sub neg) := by
  intro pc;cases rev <;> cases sub <;> cases neg <;> rfl

theorem magnitude_room (a b : ℤ) (v : ℕ) (bound : v ≤ a.natAbs+b.natAbs) :
    v.size+2 ≤ pairLength a b ∧ v < 2^(pairLength a b) := by
  let x := (binaryDigits a.natAbs).length
  let y := (binaryDigits b.natAbs).length
  have aSize : a.natAbs.size ≤ x := by dsimp [x];rw [ANT.Ch4.AdaptiveDivision.binaryDigits_width];omega
  have bSize : b.natAbs.size ≤ y := by dsimp [y];rw [ANT.Ch4.AdaptiveDivision.binaryDigits_width];omega
  have ha := (Nat.lt_size_self a.natAbs).trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (show a.natAbs.size ≤ x+y by omega))
  have hb := (Nat.lt_size_self b.natAbs).trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (show b.natAbs.size ≤ x+y by omega))
  have h : v < 2^(x+y+1) := by rw [pow_succ];omega
  have hL : pairLength a b=5+x+y := pair_length a b
  exact ⟨by have z := Nat.size_le.mpr h;omega,
    h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

structure Magnitudes (a b : ℤ) (m : Memory) : Prop where
  ptrs : PairPointers m (pairLength a b)
  left : NaturalWord m heapStart (pairLength a b) a.natAbs
  right : NaturalWord m (heapStart+pairLength a b) (pairLength a b) b.natAbs

theorem Operands.mags {a b : ℤ} {m : Memory} (h : Operands a b m) : Magnitudes a b m := ⟨h.ptrs,h.left,h.right⟩

def magnitudeResult (rev sub : Bool) (a b : ℤ) : ℕ := if sub then
  (if rev then b.natAbs-a.natAbs else a.natAbs-b.natAbs) else a.natAbs+b.natAbs

theorem arithmeticLeaf_run (P : Program) (pc B : ℕ) (m : Memory) (a b : ℤ) (rev sub neg : Bool)
    (loc : Occurs P pc (arithmeticLeaf rev sub neg)) (ready : Magnitudes a b m)
    (ordered : sub=true → if rev then a.natAbs ≤ b.natAbs else b.natAbs ≤ a.natAbs)
    (safe : StoreBound B m) (room : heapStart+3*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+(arithmeticLeaf rev sub neg).length,z⟩
      (26+26*pairLength a b) B ∧ outputMatches z [signed neg (magnitudeResult rev sub a b)] := by
  let n := pairLength a b
  let l := if rev then heapStart+n else heapStart
  let r := if rev then heapStart else heapStart+n
  let x := if rev then b.natAbs else a.natAbs
  let y := if rev then a.natAbs else b.natAbs
  let p := arithmeticPorts rev
  have iL : 128 ≤ p.left := by cases rev <;> decide
  have iR : 128 ≤ p.right := by cases rev <;> decide
  have aL : m p.left=(l:ℤ) := by cases rev <;> first | exact ready.ptrs.left | exact ready.ptrs.right
  have aR : m p.right=(r:ℤ) := by cases rev <;> first | exact ready.ptrs.left | exact ready.ptrs.right
  have left : NaturalWord m l n x := by cases rev <;> first | exact ready.left | exact ready.right
  have right : NaturalWord m r n y := by cases rev <;> first | exact ready.left | exact ready.right
  have lo : heapStart ≤ l ∧ heapStart ≤ r ∧ l+n ≤ heapStart+2*n ∧ r+n ≤ heapStart+2*n := by
    cases rev <;> simp [l,r] <;> omega
  have fits : if sub then y ≤ x else x+y < 2^n := by
    cases sub
    · have same : x+y=a.natAbs+b.natAbs := by cases rev <;> simp [x,y,add_comm]
      simpa [n,same] using (magnitude_room a b (a.natAbs+b.natAbs) le_rfl).2
    · cases rev <;> exact ordered rfl
  have same : (if sub then x-y else x+y)=magnitudeResult rev sub a b := by
    cases rev <;> cases sub <;> simp [x,y,magnitudeResult,add_comm]
  have resultFits := (magnitude_room a b (magnitudeResult rev sub a b) (by
    cases rev <;> cases sub <;> simp [magnitudeResult] <;> omega)).1
  obtain ⟨whereCalc,emit⟩ := occurs_seq (a:=stagedCombine p sub) (b:=signedOutput resultBank workWidth neg) loc
    (by cases rev <;> cases sub <;> rfl)
  obtain ⟨u,c,word,frame⟩ := stagedCombine_run P pc l r (heapStart+2*n) n x y B p m sub whereCalc
    iL iR (by change 128 ≤ 222;decide) (by change 128 ≤ 220;decide) aL aR ready.ptrs.dest ready.ptrs.width
    (by dsimp [heapStart] at lo;omega) (by dsimp [heapStart] at lo;omega) (by dsimp [heapStart];omega)
    (.inr (.inl lo.2.2.1)) (.inr (.inl lo.2.2.2)) left right fits safe (by change heapStart+3*n ≤ B at room;omega)
    (by change heapStart+3*n ≤ B at room;omega) (by change heapStart+3*n ≤ B at room;omega)
  rw [same] at word
  have addr : u resultBank=((heapStart+2*n:ℕ):ℤ) := (frame _ (by decide) (.inl (by dsimp [resultBank,heapStart];omega))).trans ready.ptrs.dest
  have wid : u workWidth=(n:ℤ) := (frame _ (by decide) (.inl (by dsimp [workWidth,heapStart];omega))).trans ready.ptrs.width
  have calcLen : (stagedCombine p sub).length=21 := by cases sub <;> rfl
  rw [calcLen] at emit
  obtain ⟨z,e,ok⟩ := signedOutput_run P (pc+21) resultBank workWidth (heapStart+2*n) n _ B u neg emit
    (by decide) (by dsimp [heapStart];omega) (by change heapStart+3*n ≤ B at room;omega) resultFits
    (word.as_inverseWord addr) wid (bound_at_end c)
  have tapeLen : (arithmeticLeaf rev sub neg).length=49 := by cases rev <;> cases sub <;> cases neg <;> rfl
  rw [tapeLen]
  exact ⟨z,boundedPath_mono (boundedPath_trans c e) (by dsimp [n];omega),ok⟩
end Ch3.SignedArithmetic
