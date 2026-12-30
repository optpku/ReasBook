/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndTape

namespace FlatnessBits.EndMachine
open BitRoutine Binary GraphJoin FieldBranch EndRows EndCriterion IntegerRows
open EndTape RowCombine ScaledInequality
open MatrixCommit (copyBits copy_spec)
open RecordBroadcast (each traverse)

def negative := (atField (0 : Fin 1)).seq ChildRestore.flag

def equal := (atField (0 : Fin 1)).seq (VectorNonzero.routine.seq
  (branch (tag true erase) (tag false erase)))

theorem equals (r : Row 0) : equal.Emits (fields r) [decide (r 0 = 0)] := by
  refine chain (got r 0) (chain (RowFilter.not_zero (r 0)) ?_)
  by_cases h : r 0 = 0
  · simp only [h,ne_eq,not_true_eq_false,decide_false,decide_true]
    exact selected _ _ false (tagged true (a := erase) ⟨1,rfl⟩)
  · simp only [decide_eq_true h,decide_eq_false h]
    exact selected _ _ true (tagged false (a := erase) ⟨1,rfl⟩)

def any (test : BitRoutine) := (each test).seq FlagInterval.seen

theorem any_read (xs : List (Row 0)) {test : BitRoutine} (g : Row 0 → Bool)
    (h : ∀ r, test.Emits (fields r) [g r]) :
    (any test).Emits (tape xs) [xs.any g] := by
  have he : (xs.flatMap (fun i => [g i])).any id = xs.any g := by
    induction xs <;> simp_all
  rw [← he]
  exact chain (traverse fields (fun i => [g i]) xs h) (FlagInterval.any_spec _)

def check := (together ((together edges constants).seq (any negative))
  (edges.seq (any equal))).seq (branch copyBits (tag false erase))

def answer (xs : List (Row 1)) :=
  !((gaps xs ++ zeros xs).any (fun i => decide (i 0 < 0))) &&
    (gaps xs).any (fun i => decide (i 0 = 0))

theorem checked (xs : List (Row 1)) : check.Emits (tape xs) [answer xs] := by
  have h := concat (formed xs) (kept xs)
  rw [← EndTape.append] at h
  have hn := chain h (any_read _ (test := negative) (fun i => decide (i 0 < 0))
    (fun i => chain (got i 0) (RowFilter.sign_bit _)))
  have hz := chain (formed xs) (any_read _ _ equals)
  refine chain (concat hn hz) ?_
  unfold answer
  cases (gaps xs ++ zeros xs).any (fun i => decide (i 0 < 0)) with
  | false => exact selected _ _ false (copy_spec _)
  | true => exact selected _ _ true (tagged false (a := erase) ⟨1,rfl⟩)

theorem correct {s : Projection.System 1} {v : Fin s.m → Row 1} (h : Represents s v) :
    check.Emits (table v) [SingletonEnds.same (Endpoints.bounds s.A s.b)] := by
  have ha : answer (plain v) = SingletonEnds.same (Endpoints.bounds s.A s.b) := by
    apply Bool.eq_iff_iff.mpr
    rw [criterion h,List.forall_mem_append]
    simp [answer,List.any_eq_true,List.any_eq_false]
  have he := checked (plain v)
  rw [ha,EndTape.tape,RowProduct.items,plain,List.flatMap_map] at he
  exact he

def routine (n : ℕ) := (IntegerProject.routine n).seq check

theorem tests (n : ℕ) : RowSingleton.Tests n (routine n) := by
  intro s
  obtain ⟨v,hv,he⟩ := IntegerProject.eliminates s
  exact chain he (correct hv)

end FlatnessBits.EndMachine
