/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowDecision
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformBits

namespace FlatnessBits.RowBounded
open Binary BitRoutine FieldBranch GraphJoin IntegerRows IntegerElim ScaledInequality
open MatrixCommit (copyBits copy_spec)
open Polynomial
variable {m n : ℕ}

def both (a b : BitRoutine) := (together a b).seq (branch (tag false erase) copyBits)

theorem and_bits {a b : BitRoutine} {x : Bits} {u v : Bool}
    (ha : a.Emits x [u]) (hb : b.Emits x [v]) : (both a b).Emits x [u && v] := by
  refine chain (concat ha hb) ?_
  cases u
  · exact selected _ _ false (tagged false (a := erase) ⟨1,rfl⟩)
  · exact selected _ _ true (copy_spec _)

def sides := both (EndMachine.any (RowFilter.neg 0)) (EndMachine.any (RowFilter.pos 0))

theorem signs {s : Projection.System 1} {v : Fin s.m → Row 1} (h : Represents s v) :
    sides.Emits (table v) [BoundedTest.twoSided s] := by
  let lt := fun i => decide (s.A i 0 < 0)
  let gt := fun i => decide (0 < s.A i 0)
  have hl (i) : (RowFilter.neg 0).Emits (fields (v i)) [lt i] := by
    simpa only [lt,Fin.last_zero,(sign h i).2.1] using RowFilter.negative (v i)
  have hg (i) : (RowFilter.pos 0).Emits (fields (v i)) [gt i] := by
    simpa only [gt,Fin.last_zero,(sign h i).1] using RowFilter.positive (v i)
  have eh {test : BitRoutine} (f : Fin s.m → Bool)
      (hf : ∀ i, test.Emits (fields (v i)) [f i]) :
      (EndMachine.any test).Emits (table v) [(List.finRange s.m).any f] := by
    have e : ∀ xs : List (Fin s.m), (xs.flatMap (fun i => [f i])).any id = xs.any f := by
      intro xs
      induction xs <;> simp_all
    rw [← e]
    exact chain (RecordBroadcast.traverse _ (fun i => [f i]) _ hf) (FlagInterval.any_spec _)
  have e : BoundedTest.twoSided s = ((List.finRange s.m).any lt && (List.finRange s.m).any gt) := by
    apply Bool.eq_iff_iff.mpr
    simp [BoundedTest.twoSided,Interval.lowers,Interval.uppers,Finset.filter_nonempty_iff,
      Finset.image_nonempty,List.any_eq_true,lt,gt]
  rw [e]
  exact and_bits (eh lt hl) (eh gt hg)

def coordinate (j : Fin n) :=
  (ObjectiveGraph.routine (some j)).seq ((IntegerProject.routine n).seq sides)

theorem projected (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Fin n) :
    (coordinate j).Emits (system A b) [BoundedTest.twoSided (BoundedTest.coord A b j)] := by
  obtain ⟨w,hw,he⟩ := IntegerProject.eliminates (n := n)
    ⟨m+2,Graph.mat A (Pi.single j 1),Graph.rhs b⟩
  exact chain (ObjectiveGraph.emits A b (some j)) (chain he (signs hw))

def allTrue : BitRoutine :=
  ⟨UniformBits.code true,fun x => x+3,⟨X+3,by intro x; simp⟩⟩

def routine (n : ℕ) :=
  (RowArithmetic.gather coordinate (List.finRange n)).seq allTrue

theorem tested (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (routine n).Emits (system A b) [BoundedTest.check A b] := by
  let f := fun j => BoundedTest.twoSided (BoundedTest.coord A b j)
  have h := RowArithmetic.gathered coordinate (fun i => [f i]) (List.finRange n) (projected A b)
  have e : ∀ xs : List (Fin n), xs.flatMap (fun i => [f i]) = xs.map f := by
    intro xs
    induction xs <;> simp_all
  rw [e,← List.ofFn_eq_map] at h
  refine chain h ?_
  have g := run_mono (UniformBits.execution true (List.ofFn f)) (UniformBits.bound true _)
  have he : (List.ofFn f).all (fun t => t == true) = BoundedTest.check A b := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true,BoundedTest.check,f]
  rw [he] at g
  exact ⟨_,g⟩

end FlatnessBits.RowBounded
