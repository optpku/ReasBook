/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameLift
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameTail
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameReverse

/-! Two programs operating on adjacent fields, and applications to
ordinary bit string equality and signed rational output. -/
namespace FlatnessBits.FramePair
open Binary Polynomial

noncomputable def pair (tag : Bool) (p q : Solver) :=
  ProgramChain.compose (FrameTail.lift q) (FrameMachine.headSolver tag p)

theorem produces (tag : Bool) {p q : Solver} {x y a b : Bits}
    (hp : p.Produces x a) (hq : q.Produces y b) :
    (pair tag p q).Produces (frame x ++ y) (FrameMachine.output tag a ++ b) :=
  ProgramChain.produces (FrameTail.produces x hq) (FrameMachine.head_spec tag b hp)

noncomputable def equality :=
  ProgramChain.compose (FrameMachine.headSolver true FrameReverse.solver) FrameReverse.compareSolver

def compareCode :=
  ProgramChain.chain (FrameMachine.code false true FrameReverse.code) InputEquality.code

theorem compare (x y : Bits) : equality.Produces (frame x ++ y) [decide (x = y)] :=
  ProgramChain.produces (FrameMachine.head_spec true y (FrameReverse.produces x))
    (FrameReverse.compare_spec x y)

noncomputable def unsigned : Solver := ⟨EmitNatural.code,7*X+5⟩

theorem unsigned_spec (w a : ℕ) (h : a.size ≤ w) :
    unsigned.Produces (word w a) (natural a) := by
  refine ⟨EmitNatural.cost w a,?_⟩
  simp only [unsigned,eval_add,eval_mul,eval_X,eval_ofNat]
  exact EmitNatural.execution w a h

noncomputable def fieldSolver := pair false SignedOutput.solver unsigned

def fieldCode := ProgramChain.chain (FrameTail.code EmitNatural.code)
  (FrameMachine.code false false SignedOutput.code)

def record (q : ℚ) : Bits :=
  frame (word (EncodingSize.integer q.num) q.num) ++ word q.den.size q.den

theorem field_spec (q : ℚ) : fieldSolver.Produces (record q) (rational q) :=
  produces false (SignedOutput.produces _ q.num le_rfl) (unsigned_spec _ q.den le_rfl)

theorem record_length (q : ℚ) : (record q).length ≤ 2*(rational q).length := by
  simp only [record,List.length_append,SignedSum.frame_size,word_length,rational,integer,
    List.length_cons,natural_length,EncodingSize.integer_eq]
  omega

def fieldFuel (n : ℕ) :=
  let a := 7*n+5+2*n
  (2*a+4*SignedOutput.fuel a+4) + ProgramChain.allowance n a + 1

theorem field_eval (n : ℕ) : fieldSolver.bound.eval n = fieldFuel n := by
  change (ProgramChain.budget (FrameTail.lift unsigned).bound
    (FrameMachine.headSolver false SignedOutput.solver).bound).eval n = _
  rw [ProgramChain.budget_eval]
  simp only [FrameTail.lift,unsigned,FrameMachine.headSolver,SignedOutput.solver,
    eval_add,eval_mul,eval_X,eval_ofNat,SignedOutput.bound_eval,fieldFuel]

theorem frame_eq (x : Bits) : frame x = x.flatMap (fun b ↦ [true,b]) ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [frame,ih,List.flatMap_cons,List.cons_append,List.nil_append]

theorem natural_frame (x : ℕ) : natural x = frame x.bits := (frame_eq _).symm

end FlatnessBits.FramePair
