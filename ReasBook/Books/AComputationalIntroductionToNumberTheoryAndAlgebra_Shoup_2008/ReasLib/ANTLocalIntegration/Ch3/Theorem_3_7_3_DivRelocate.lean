/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivLayout
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

structure DivMeta (a b : ℤ) (m : Memory) : Prop where
  count : m workWidth=((pairLength a b):ℤ)
  leftWidth : m firstWidth=((bitLength a):ℤ)
  rightWidth : m wordWidth=((bitLength b):ℤ)
  firstSign : m signA=signBit (asBool a)
  secondSign : m signB=signBit (asBool b)
  clearLength : m clearCount=((13*pairLength a b:ℕ):ℤ)
structure DivAreas (a b : ℤ) (m : Memory) : Prop extends DivMeta a b m where
  banks : ∀ p ∈ bankTable, m p.1=((divBank (pairLength a b) p.2):ℤ)

theorem DivMeta.keep {a b : ℤ} {m z : Memory} (v : DivMeta a b m)
    (frame : ∀ i, 128 ≤ i → i < 259 → z i=m i) : DivMeta a b z := by
  exact ⟨(frame _ (by decide) (by decide)).trans v.count,(frame _ (by decide) (by decide)).trans v.leftWidth,
    (frame _ (by decide) (by decide)).trans v.rightWidth,(frame _ (by decide) (by decide)).trans v.firstSign,
    (frame _ (by decide) (by decide)).trans v.secondSign,(frame _ (by decide) (by decide)).trans v.clearLength⟩

theorem DivAreas.keep {a b : ℤ} {m z : Memory} (v : DivAreas a b m)
    (frame : ∀ i, 128 ≤ i → i < 259 → z i=m i) : DivAreas a b z := by
  refine ⟨v.toDivMeta.keep frame,fun p hp => (frame p.1 ?_ ?_).trans (v.banks p hp)⟩ <;>
    rcases p with ⟨r,k⟩ <;> simp [bankTable] at hp <;>
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

def divBeforeWrites : List ControlWrite :=
  [⟨signB,.add,ind signAddress,imm 0⟩,⟨clearCount,.mul,reg workWidth,imm 13⟩]
def startDivision := seq (controlTape divBeforeWrites) (controlTape (bankWrites bankTable))

theorem startDivision_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc startDivision) (ready : MulLayout a b m) (safe : StoreBound B m)
    (space : 259+15*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+14,z⟩ 14 B ∧ DivAreas a b z ∧ Magnitudes a b z := by
  let n := pairLength a b
  let bit := signBit (asBool b)
  let s := Function.update m signB bit
  let u := Function.update s clearCount ((13*n:ℕ):ℤ)
  have wb : s workWidth=(n:ℤ) := by simpa [s,signB,workWidth,n] using ready.ptrs.width
  have trace : ControlTrace B divBeforeWrites m u := by
    apply ControlTrace.next (c:=⟨signB,.add,ind signAddress,imm 0⟩) (m:=m) (x:=bit) (y:=0) (z:=bit)
      ready.readSign rfl (by simp [arithmetic]) (by cases hb : asBool b <;> simp [bit,signBit,hb] <;> omega)
    apply ControlTrace.next (c:=⟨clearCount,.mul,reg workWidth,imm 13⟩) (m:=s) (x:=(n:ℤ)) (y:=13) (z:=((13*n:ℕ):ℤ))
      (congrArg some wb) rfl (by simp [arithmetic,mul_comm]) (by change 13*n ≤ B;change 259+15*n ≤ B at space;omega)
    exact .empty _
  obtain ⟨before,banks⟩ := occurs_seq (a:=controlTape divBeforeWrites) loc rfl
  have pre := controlTape_run P pc B divBeforeWrites m u before trace safe
  have wid : u workWidth=(n:ℤ) := by simpa [u,clearCount,workWidth] using wb
  obtain ⟨z,q,areas,stable⟩ := bank_layout_run P (pc+2) B n u wid banks (bound_at_end pre) space
  have same (i : ℕ) (off : i < 232 ∨ 237 < i) (s1 : i≠signB) (s2 : i≠clearCount) : z i=m i :=
    (stable i off).trans (by simp [u,s,Function.update_of_ne,s1,s2])
  refine ⟨z,boundedPath_trans pre q,⟨⟨(stable _ (.inl (by decide))).trans wid,?_,?_,?_,?_,?_⟩,areas⟩,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩⟩
  · exact (same _ (.inl (by decide)) (by decide) (by decide)).trans ready.widthA
  · exact (same _ (.inl (by decide)) (by decide) (by decide)).trans ready.widthB
  · exact (same _ (.inl (by decide)) (by decide) (by decide)).trans ready.signLeft
  · rw [stable _ (.inl (by decide))];simp [u,s,signB,clearCount,bit]
  · rw [stable _ (.inr (by decide))];simp [u,n]
  · exact (same _ (.inl (by decide)) (by decide) (by decide)).trans ready.ptrs.left
  · exact (same _ (.inl (by decide)) (by decide) (by decide)).trans ready.ptrs.right
  · exact (stable _ (.inl (by decide))).trans wid
  · exact (same _ (.inl (by decide)) (by decide) (by decide)).trans ready.ptrs.dest
  · exact ready.left.transport fun i hi => same _ (.inr (by dsimp [heapStart];omega))
      (by dsimp [signB,heapStart];omega) (by dsimp [clearCount,heapStart];omega)
  · exact ready.right.transport fun i hi => same _ (.inr (by dsimp [heapStart];omega))
      (by dsimp [signB,heapStart];omega) (by dsimp [clearCount,heapStart];omega)

def moveNumerator := stagedTransfer ⟨operandA,numeratorBank,workWidth⟩ false
def moveDivisor := stagedTransfer ⟨operandB,divisorBank,workWidth⟩ false
def clearDivHeap := stagedTransfer ⟨workingRemainder,workingRemainder,clearCount⟩ true
def relocateInputs := seq moveNumerator (seq moveDivisor clearDivHeap)

structure DivInput (a b : ℤ) (m : Memory) : Prop extends DivAreas a b m where
  numerator : NaturalWord m 259 (pairLength a b) a.natAbs
  divisor : NaturalWord m (divBank (pairLength a b) 1) (pairLength a b) b.natAbs
  binary : BinaryHeap (divBank (pairLength a b) 15) m
  blank : ∀ i, divBank (pairLength a b) 2 ≤ i → i < divBank (pairLength a b) 15 → m i=0

theorem relocateInputs_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc relocateInputs) (regions : DivAreas a b m) (inputs : Magnitudes a b m)
    (safe : StoreBound B m) (space : 300+15*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+27,z⟩ (12+90*pairLength a b) B ∧ DivInput a b z := by
  let n := pairLength a b
  change 300+15*n ≤ B at space
  obtain ⟨aloc,more⟩ := occurs_seq (a:=moveNumerator) loc rfl
  obtain ⟨bloc,cloc⟩ := occurs_seq (a:=moveDivisor) more rfl
  have aPtr : m numeratorBank=(259:ℤ) := by simpa [divBank] using regions.banks (numeratorBank,0) (by simp [bankTable])
  obtain ⟨v,pa,aa,fa⟩ := stagedTransfer_run P pc heapStart 259 n B ⟨operandA,numeratorBank,workWidth⟩ m false aloc
    (by decide) (by decide) (by decide) inputs.ptrs.left aPtr regions.count (by decide) (by decide)
    (by dsimp [heapStart];omega) (by omega) (.inl (by decide)) safe
  have regsA (i : ℕ) (h : 128 ≤ i) (h' : i < 259) := fa i h (.inl h')
  have areaA := regions.keep regsA
  have ba : v operandB=((heapStart+n:ℕ):ℤ) := (regsA _ (by decide) (by decide)).trans inputs.ptrs.right
  have bPtr : v divisorBank=((259+n:ℕ):ℤ) := by simpa [divBank,n] using areaA.banks (divisorBank,1) (by simp [bankTable])
  obtain ⟨w,pb,bb,fb⟩ := stagedTransfer_run P (pc+9) (heapStart+n) (259+n) n B ⟨operandB,divisorBank,workWidth⟩ v false bloc
    (by decide) (by decide) (by decide) ba bPtr areaA.count (by dsimp [heapStart];omega) (by omega)
    (by dsimp [heapStart];omega) (by omega) (.inl (by dsimp [heapStart];omega)) (bound_at_end pa)
  have regsB (i : ℕ) (h : 128 ≤ i) (h' : i < 259) := fb i h (.inl (by omega : i < 259+n))
  have areaB := areaA.keep regsB
  let rem := 259+2*n
  have remP : w workingRemainder=(rem:ℤ) := areaB.banks (workingRemainder,2) (by simp [bankTable])
  obtain ⟨z,pcz,zeros,fc⟩ := stagedTransfer_run P (pc+9+9) rem rem (13*n) B ⟨workingRemainder,workingRemainder,clearCount⟩ w true cloc
    (by decide) (by decide) (by decide) remP remP areaB.clearLength (by dsimp [rem];omega) (by dsimp [rem];omega)
    (by dsimp [rem];omega) (by dsimp [rem];omega) (.inl le_rfl) (bound_at_end pb)
  have regsC (i : ℕ) (h : 128 ≤ i) (h' : i < 259) := fc i h (.inl (by dsimp [rem];omega : i < rem))
  have left : NaturalWord z 259 n a.natAbs := by
    refine ⟨inputs.left.fits,?_⟩
    intro i hi
    exact (fc _ (by omega) (.inl (by dsimp [rem];omega))).trans
      ((fb _ (by omega) (.inl (by omega))).trans ((aa i hi).trans (inputs.left.digits i hi)))
  have right : NaturalWord z (259+n) n b.natAbs := by
    refine ⟨inputs.right.fits,?_⟩
    intro i hi
    exact (fc _ (by omega) (.inl (by dsimp [rem];omega))).trans
      ((bb i hi).trans ((fa _ (by dsimp [heapStart];omega) (.inr (by dsimp [heapStart];omega))).trans (inputs.right.digits i hi)))
  have blank (i : ℕ) (lo : rem ≤ i) (hi : i < 259+15*n) : z i=0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact zeros j (by dsimp [rem] at hi;omega)
  refine ⟨z,boundedPath_mono (boundedPath_trans pa (boundedPath_trans pb pcz)) (by dsimp [n];omega),
    ⟨areaB.keep regsC,left,by simpa [divBank,n] using right,?_,blank⟩⟩
  intro i lo hi
  change i < 259+15*n at hi
  by_cases a1 : i < 259+n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    rcases left.binary j (by omega) with h|h <;> rw [h] <;> decide
  by_cases b1 : i < rem
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a1)
    rcases right.binary j (by dsimp [rem] at b1;omega) with h|h <;> rw [h] <;> decide
  rw [blank i (by omega) hi];decide
end Ch3.SignedArithmetic
