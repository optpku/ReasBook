/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedOutput
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open ANTLocal.RandomIntRAM (deterministicCode)

def accurate (b : Block) := ∀ pc, (deterministicCode (b.emit pc)).length=b.length
theorem accurate_seq {a b : Block} (ha : accurate a) (hb : accurate b) : accurate (seq a b) := by
  intro e
  simpa [seq,deterministicCode] using congrArg₂ Nat.add (ha e) (hb (e+a.length))

def jumpTest (test : Comparison) (a b : Operand) (offset : ℕ) : Block :=
  ⟨1,fun pc => [.deterministic (.branch test a b (pc+1+offset))]⟩

def twoWay (test : Comparison) (a b : Operand) (no yes : Block) : Block :=
  seq (jumpTest test a b (no.length+1)) (seq no (seq (jumpTest .eq (imm 0) (imm 0) yes.length) yes))

theorem accurate_twoWay {test : Comparison} {a b : Operand} {no yes : Block}
    (hn : accurate no) (hy : accurate yes) : accurate (twoWay test a b no yes) :=
  accurate_seq (fun _ => rfl) (accurate_seq hn (accurate_seq (fun _ => rfl) hy))

/-- Both branches can be reasoned about independently at the actual code address
where they were laid out and still yield a single bounded path to the join. -/
theorem twoWay_run (P : Program) (pc B T : ℕ) (m : Memory) (test : Comparison) (a b : Operand)
    (x y : ℤ) (no yes : Block) (done : Memory → Prop)
    (loc : Occurs P pc (twoWay test a b no yes)) (ln : accurate no)
    (ra : ANTLocal.IntRAM.read m a=some x) (rb : ANTLocal.IntRAM.read m b=some y)
    (safe : StoreBound B m)
    (falseRun : comparison test x y=false → ∀ e, Occurs P e no →
      ∃ out, BoundedPath P ⟨e,m⟩ ⟨e+no.length,out⟩ T B ∧ done out)
    (trueRun : comparison test x y=true → ∀ e, Occurs P e yes →
      ∃ out, BoundedPath P ⟨e,m⟩ ⟨e+yes.length,out⟩ T B ∧ done out) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+(twoWay test a b no yes).length,out⟩ (T+2) B ∧ done out := by
  obtain ⟨testLoc,body⟩ := occurs_seq (a:=jumpTest test a b (no.length+1)) loc rfl
  obtain ⟨noLoc,tail⟩ := occurs_seq (a:=no) body (ln _)
  obtain ⟨jumpLoc,yesLoc⟩ := occurs_seq (a:=jumpTest .eq (imm 0) (imm 0) yes.length) tail rfl
  have get : P.getD pc .halt=.branch test a b (pc+1+(no.length+1)) := testLoc ⟨0,by change 0<1;decide⟩
  have go : P.getD (pc+1+no.length) .halt=.branch .eq (imm 0) (imm 0) (pc+1+no.length+1+yes.length) :=
    jumpLoc ⟨0,by change 0<1;decide⟩
  have join : pc+(twoWay test a b no yes).length=pc+1+no.length+1+yes.length := by
    change pc+(1+(no.length+(1+yes.length)))=_
    omega
  rw [join]
  by_cases active : comparison test x y=true
  · have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1+no.length+1,m⟩ 1 B :=
      unchangedStep (by rw [step,get];simp [ra,rb,active,Nat.add_assoc]) safe
    obtain ⟨out,p,ok⟩ := trueRun active _ yesLoc
    exact ⟨out,boundedPath_mono (boundedPath_trans first p) (by omega),ok⟩
  · have inactive : comparison test x y=false := Bool.eq_false_iff.mpr active
    have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B :=
      unchangedStep (by rw [step,get];simp [ra,rb,inactive]) safe
    obtain ⟨out,p,ok⟩ := falseRun inactive _ noLoc
    have last : BoundedPath P ⟨pc+1+no.length,out⟩ ⟨pc+1+no.length+1+yes.length,out⟩ 1 B :=
      unchangedStep (by rw [step,go];simp [ANTLocal.IntRAM.read,comparison]) (bound_at_end p)
    exact ⟨out,boundedPath_mono (boundedPath_trans first (boundedPath_trans p last)) (by omega),ok⟩
end Ch3.SignedArithmetic
