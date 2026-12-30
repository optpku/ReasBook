/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagBudget
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoundedTest

/-! A finite test for coefficients of both strict signs. Apply it to
one-dimensional projections before evaluating endpoints. -/
namespace FlatnessBits.FlagInterval
open Polynomial
open BitRoutine (chain)

def code : Program :=
  [.pop false 2 0 1,.pop false 3 1 1,.emit false 4,.emit true 4,.halt]

def seen : BitRoutine :=
  ⟨code,fun n ↦ n+3,⟨X+3,fun n ↦ by simp⟩⟩

private theorem scan (x : Bits) (b : Bool) :
    execute code (x.length+3) ⟨if b then 1 else 0,x,[],[]⟩ =
      some ([b || x.any id],x.length+3) := by
  induction x generalizing b with
  | nil => cases b <;> rfl
  | cons a x ih =>
    have e : execute code (x.length+3+1) ⟨if b then 1 else 0,a::x,[],[]⟩ =
        (do
          let t ← execute code (x.length+3) ⟨if b || a then 1 else 0,x,[],[]⟩
          return (t.1,t.2+1)) := by cases b <;> cases a <;> rfl
    rw [List.length_cons,show x.length+1+3 = x.length+3+1 by omega,e,ih]
    cases b <;> cases a <;> rfl

theorem any_spec (x : Bits) : seen.Emits x [x.any id] := ⟨_,scan x false⟩

theorem has_pair (s : Projection.System 1) :
    (ProjectionPairs.pairs (n := 0) s.A).any id = BoundedTest.twoSided s := by
  apply Bool.eq_iff_iff.mpr
  rw [BoundedTest.twoSided,decide_eq_true_eq]
  simp only [ProjectionPairs.pairs,ProjectionPairs.pos,ProjectionPairs.neg,List.any_eq_true,
    List.mem_flatMap,List.mem_map,List.mem_finRange,true_and,Interval.lowers,Interval.uppers,
    Finset.image_nonempty,Finset.filter_nonempty_iff,Finset.mem_univ]
  simp only [id_eq,exists_exists_eq_and,exists_eq_right,Bool.and_eq_true,
    decide_eq_true_eq,Fin.last_zero]
  grind

def routine := ColumnPass.onSigns 1 (ColumnSelection.atCol 0) false
  (ProjectionFlags.cross.seq seen)

theorem produces (s : Projection.System 1) :
    routine.Emits (system s.A s.b) [BoundedTest.twoSided s] := by
  rw [← has_pair]
  exact ColumnPass.onLast (n := 0) s.b s.A
    (chain (ProjectionFlags.cross_spec _) (any_spec _))

def test (s : Projection.System 1) : Option (Bool × ℕ) := do
  let xs := system s.A s.b
  let ([b],t) ← run routine.code xs (routine.fuel xs.length) | none
  return (b,t)

theorem measured (s : Projection.System 1) : ∃ t,
    test s = some (BoundedTest.twoSided s,t) ∧ t ≤ routine.fuel (system s.A s.b).length := by
  obtain ⟨t,ht,_,hb⟩ := BitRoutine.measured (produces s)
  exact ⟨_,by simp [test,ht],hb⟩

end FlatnessBits.FlagInterval
