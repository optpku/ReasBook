/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_Choice
@[expose] public section
namespace Ch3.SignedArithmetic
open ANT.Ch4 ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision ANT.Ch4.SignedTrace
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication
open ANTLocal.RandomIntRAM (deterministicCode)

/-- The trace copier normally emits a nonnegative first entry. Restore the
actual sign of the quotient after copying the two encoded words. -/
def signedDrain (negative : Bool) : Block :=
  seq signedFinishBlock (op (.arithmetic .add (imm (if negative then 1 else 0)) (imm 0) (.direct 1)))

theorem signedDrain_run (P : Program) (pc base priorWidth width B : ℕ) (rows tail : List ℤ)
    (m : Memory) (negative : Bool) (loc : Occurs P pc (signedDrain negative))
    (above : 68 ≤ base) (buffer : TraceBuffer m base priorWidth rows)
    (layout : rows.flatMap serializeInteger = (if negative then 1 else 0)::(width:ℤ)::tail)
    (safe : BoundedMemory m B) (room : base+2+tail.length+1 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+19,out⟩ (15+5*tail.length) B ∧ outputMatches out rows := by
  obtain ⟨inside,patch⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq (a:=signedFinishBlock) loc rfl
  obtain ⟨head,finish⟩ := signedFinish_placement inside
  have second := buffer.data 1 (by rw [layout]; simp)
  rw [layout] at second
  change m (base+1)=(width:ℤ) at second
  obtain ⟨z,reload,written,frame⟩ :=
    signedHead_run P pc base width B m head above (by omega) buffer.start second safe
  have start : z traceStart=(base:ℤ) :=
    (frame _ (by decide) (by decide)).trans buffer.start
  have count : z traceCount=(rows.length:ℤ) :=
    (frame _ (by decide) (by decide)).trans buffer.count
  have startCursor : z traceCursor=((base+2+tail.length:ℕ):ℤ) := by
    rw [frame _ (by decide) (by decide),buffer.cursor,layout]
    simp only [List.length_cons]
    congr 1
    omega
  have contents : ∀ j<tail.length, z (base+2+j)=tail.getD j 0 := by
    intro j hj
    have bound : 2+j < (rows.flatMap serializeInteger).length := by
      rw [layout]
      simp only [List.length_cons]
      omega
    have h := buffer.data (2+j) bound
    rw [layout,←Nat.add_assoc,Nat.add_comm 2 j] at h
    change m (base+2+j)=tail.getD j 0 at h
    rw [frame _ (by omega) (by change base+2+j ≠ 67;omega),h]
  obtain ⟨out,drain,data⟩ := traceFinish_run P (pc+2) base rows.length width B tail z
    finish above start count written startCursor contents reload.output room
  have both : BoundedPath P ⟨pc,m⟩ ⟨pc+18,out⟩ (14+5*tail.length) B := by
    simpa only [←Nat.add_assoc,Nat.reduceAdd] using reload.trans drain
  let sign : ℤ := if negative then 1 else 0
  let result := Function.update out 1 sign
  have store : P.getD (pc+18) .halt=.arithmetic .add (imm sign) (imm 0) (.direct 1) := patch ⟨0,by change 0<1;decide⟩
  have one : step P ⟨pc+18,out⟩ = some ⟨pc+19,result⟩ := by
    rw [step,store]
    simp [ANTLocal.IntRAM.read,imm,address,arithmetic,result]
  have small : sign.natAbs≤B := by cases negative <;> simp [sign] <;> omega
  have last : BoundedPath P ⟨pc+18,out⟩ ⟨pc+19,result⟩ 1 B :=
    BoundedPath.single ⟨1,by decide,one⟩ both.output (both.output.write small)
  refine ⟨result,(both.trans last).widen (by omega),?_⟩
  intro j hj
  simp only [serialize,layout,List.length_cons] at hj ⊢
  by_cases atSign : j=1
  · subst j; simp [result,sign]
  · dsimp only [result]
    rw [Function.update_of_ne atSign]
    rw [data j (by omega)]
    match j with
    | 0 => rfl
    | 1 => contradiction
    | _+2 => rfl
end Ch3.SignedArithmetic
end
