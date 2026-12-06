/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivLayout
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedDivision

@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4 ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANTLocal.RandomIntRAM (deterministicCode)

structure CorrectionPointers (a b : ℤ) (m : Memory) : Prop where
  width : m workWidth=((pairLength a b):ℤ)
  source : m operandA=(259:ℤ)
  divAddress : m operandB=((divBank (pairLength a b) 1):ℤ)
  remAddress : m 221=((divBank (pairLength a b) 4):ℤ)
  quotientAddress : m resultBank=((divBank (pairLength a b) 12):ℤ)
  signLeft : m signA=signBit (asBool a)
  signRight : m signB=signBit (asBool b)

theorem CorrectionPointers.keep {a b : ℤ} {m z : Memory} (h : CorrectionPointers a b m)
    (fr : ∀ i, 128 ≤ i → i<259 → z i=m i) : CorrectionPointers a b z :=
  ⟨(fr _ (by decide) (by decide)).trans h.width,(fr _ (by decide) (by decide)).trans h.source,
   (fr _ (by decide) (by decide)).trans h.divAddress,(fr _ (by decide) (by decide)).trans h.remAddress,
   (fr _ (by decide) (by decide)).trans h.quotientAddress,(fr _ (by decide) (by decide)).trans h.signLeft,
   (fr _ (by decide) (by decide)).trans h.signRight⟩

structure CorrectionWords (a b : ℤ) (q r : ℕ) (m : Memory) : Prop extends CorrectionPointers a b m where
  quotient : NaturalWord m (divBank (pairLength a b) 12) (pairLength a b) q
  remainder : NaturalWord m (divBank (pairLength a b) 4) (pairLength a b) r

theorem DivisionWords.pair {a b : ℤ} {m : Memory} (v : DivisionWords a b m) :
    CorrectionWords a b (a.natAbs/b.natAbs) (a.natAbs%b.natAbs) m :=
  ⟨⟨v.width,v.source,v.divAddress,v.remAddress,v.quotientAddress,v.signLeft,v.signRight⟩,v.quotient,v.remainder⟩

theorem DivisionWords.preserve {a b : ℤ} {m z : Memory} (v : DivisionWords a b m)
    (fr : ∀ i, 128 ≤ i → (i<259 ∨ 259+pairLength a b ≤ i) → z i=m i) : DivisionWords a b z := by
  let n:=pairLength a b
  have p:=v.pair.toCorrectionPointers.keep fun i hi top => fr i hi (.inl top)
  refine ⟨p.width,p.source,p.divAddress,p.remAddress,p.quotientAddress,p.signLeft,p.signRight,?_,?_,?_⟩
  all_goals first | apply v.divisor.transport | apply v.remainder.transport | apply v.quotient.transport
  all_goals intro i hi; apply fr <;> dsimp [divBank] <;> omega

def correctFlag (a b : ℤ) : Bool := (asBool a != asBool b) && decide (a.natAbs%b.natAbs ≠ 0)
def floorQMag (a b : ℤ) := a.natAbs/b.natAbs+(if correctFlag a b then 1 else 0)
def floorRMag (a b : ℤ) := if correctFlag a b then b.natAbs-a.natAbs%b.natAbs else a.natAbs%b.natAbs

def putOne : Block := ⟨1,fun _ => [.deterministic (.arithmetic .add (imm 1) (imm 0) (.direct 259))]⟩
def makeOne := seq (stagedTransfer ⟨operandA,operandA,workWidth⟩ true) putOne
def addFloorQ := stagedCombine ⟨resultBank,operandA,resultBank,workWidth⟩ false
def subtractFloorR := stagedCombine ⟨operandB,221,221,workWidth⟩ true
def correctMagnitudes := seq makeOne (seq addFloorQ subtractFloorR)

theorem makeOne_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (ready : DivisionWords a b m) (loc : Occurs P pc makeOne) (safe : StoreBound B m)
    (room : 259+16*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+10,z⟩ (5+6*pairLength a b) B ∧ DivisionWords a b z ∧
      NaturalWord z 259 (pairLength a b) 1 := by
  let n:=pairLength a b
  have pos : 0<n := by have h:=pair_length a b;change n=_ at h;omega
  obtain ⟨clear,write⟩:=occurs_seq (a:=stagedTransfer ⟨operandA,operandA,workWidth⟩ true) loc rfl
  obtain ⟨mid,path,blank,frame⟩ := stagedTransfer_run P pc 259 259 n B ⟨operandA,operandA,workWidth⟩ m true
    clear (by decide) (by decide) (by decide) ready.source ready.source ready.width le_rfl le_rfl
    (by omega) (by omega) (.inl le_rfl) safe
  have fetch : P.getD (pc+9) .halt=.arithmetic .add (imm 1) (imm 0) (.direct 259) :=
    write ⟨0,by decide⟩
  let z:=Function.update mid 259 (1:ℤ)
  have one : BoundedPath P ⟨pc+9,mid⟩ ⟨pc+9+1,z⟩ 1 B :=
    registerWrite_path fetch (x:=1) (y:=0) rfl rfl (by decide) rfl (boundedPath_final path) (by change 1 ≤ B;omega)
  refine ⟨z,boundedPath_mono (boundedPath_trans path one) (by omega),ready.preserve ?_,?_,?_⟩
  · intro i hi out
    have ne : i ≠ 259 := by omega
    exact (Function.update_of_ne ne _ _).trans (frame _ hi out)
  · exact Nat.one_lt_pow (by omega : n ≠ 0) (by decide)
  · intro i hi
    by_cases atZero : i=0
    · subst i;simp [z,bit]
    · rw [show z (259+i)=mid (259+i) from Function.update_of_ne (by omega) _ _,blank i hi]
      have bound : 1<2^i := Nat.one_lt_pow (by omega) (by decide)
      simp [bit,Nat.div_eq_of_lt bound]

theorem correctMagnitudes_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory) (bne : b ≠ 0)
    (ready : DivisionWords a b m) (loc : Occurs P pc correctMagnitudes)
    (safe : StoreBound B m) (room : 259+16*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+52,z⟩ (19+36*pairLength a b) B ∧
      CorrectionWords a b (a.natAbs/b.natAbs+1) (b.natAbs-a.natAbs%b.natAbs) z := by
  let n:=pairLength a b
  let Q:=divBank n 12
  let R:=divBank n 4
  let D:=divBank n 1
  have lp : 259 ≤ Q ∧ 259 ≤ R ∧ 259 ≤ D ∧ D+n ≤ R ∧ R+n ≤ Q ∧ Q+n ≤ B := by
    dsimp [Q,R,D,n,divBank];omega
  have qb : a.natAbs/b.natAbs+1 < 2^n := (magnitude_room a b _ (by
    have := Nat.div_le_self a.natAbs b.natAbs
    have := Int.natAbs_pos.mpr bne
    omega)).2
  obtain ⟨mk,rest⟩:=occurs_seq (a:=makeOne) loc rfl
  obtain ⟨add,sub⟩:=occurs_seq (a:=addFloorQ) rest rfl
  obtain ⟨s,path,words,one⟩:=makeOne_run P pc B a b m ready mk safe room
  obtain ⟨u,inc,qw,fr⟩:=stagedCombine_run P (pc+10) Q 259 Q n (a.natAbs/b.natAbs) 1 B
    ⟨resultBank,operandA,resultBank,workWidth⟩ s false add
    (by decide) (by decide) (by decide) (by decide) words.quotientAddress words.source words.quotientAddress words.width
    lp.1 le_rfl lp.1 (.inl rfl) (.inr (.inl (by dsimp [Q,divBank];omega))) words.quotient one qb
    (boundedPath_final path) (by omega) (by omega) (by omega)
  have keep (i : ℕ) (hi : 128 ≤ i) (out : i<Q) : u i=s i := fr i hi (.inl out)
  have ptrs:=words.pair.toCorrectionPointers.keep fun i hi endAt => keep i hi (by omega)
  have dw : NaturalWord u D n b.natAbs := outside_word words.divisor fr (by omega) (.inl (by omega))
  have rwrd : NaturalWord u R n (a.natAbs%b.natAbs) := outside_word words.remainder fr (by omega) (.inl (by omega))
  obtain ⟨z,diff,rwrd',save⟩:=stagedCombine_run P (pc+10+21) D R R n b.natAbs (a.natAbs%b.natAbs) B
    ⟨operandB,221,221,workWidth⟩ u true sub
    (by decide) (by decide) (by decide) (by decide) ptrs.divAddress ptrs.remAddress ptrs.remAddress ptrs.width
    lp.2.2.1 lp.2.1 lp.2.1 (.inr (.inl (by omega))) (.inl rfl) dw rwrd
    (Nat.mod_lt _ (Int.natAbs_pos.mpr bne)).le (boundedPath_final inc) (by omega) (by omega) (by omega)
  exact ⟨z,boundedPath_mono (boundedPath_trans path (boundedPath_trans inc diff)) (by dsimp [n];omega),
    ⟨ptrs.keep (fun i hi u => save _ hi (.inl (by omega))),outside_word (a:=Q) (w:=n) qw save (by omega) (.inr (by omega)),rwrd'⟩⟩

end Ch3.SignedArithmetic
