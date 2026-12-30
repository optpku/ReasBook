/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndCriterion

namespace FlatnessBits.EndTape
open Binary BitRoutine GraphJoin FieldBranch EndRows EndCriterion IntegerRows
open IntegerElim ScaledInequality RowProduct
open MatrixCommit (copyBits copy_spec)
open RecordBroadcast (each)
open DescentPacket (wrap framed)
open OperandBundle (fork paired)

def tape {n : ℕ} (xs : List (Row n)) := items fields xs

theorem append {n : ℕ} (xs ys : List (Row n)) :
    tape (xs ++ ys) = tape xs ++ tape ys := List.flatMap_append

def fallback (z : Row 1) :=
  (together PortBatch.test copyBits).seq
    (branch (erase.seq (AttachWord.routine (tape [z]))) copyBits)

theorem padded (z : Row 1) (xs : List (Row 1)) :
    (fallback z).Emits (tape xs) (tape (pad z xs)) := by
  have h := concat (PortBatch.tested (tape xs)) (copy_spec _)
  cases xs with
  | nil =>
    have he := AttachWord.emits (tape [z]) []
    rw [List.append_nil] at he
    exact chain h (selected _ _ false (chain (a := erase) ⟨1,rfl⟩ he))
  | cons x xs =>
    have hn : (tape (x::xs)).isEmpty = false := by
      simp only [tape,items,List.flatMap_cons,Function.comp_apply]
      cases fields x <;> rfl
    rw [hn] at h
    exact chain h (selected _ _ true (copy_spec _))

def side (test : BitRoutine) (z : Row 1) :=
  (each (RowFilter.keep test (wrap false))).seq ((fallback z).seq mark)

theorem marked (test : BitRoutine) (z : Row 1) (xs : List (Row 1)) (f : Row 1 → Bool)
    (h : ∀ i, test.Emits (fields i) [f i]) :
    (side test z).Emits (tape xs) (PortBatch.pack (RowProduct.pairs fields (pad z (xs.filter f)))) :=
  chain (RowFilter.filtered fields xs f (frame ∘ fields) h (fun i => framed _))
    (chain (padded z _) (packed _ _))

def edges :=
  (fork (side (RowFilter.neg 0) ![0,-1]) (side (RowFilter.pos 0) ![0,1])).seq
    (cross (RowCombine.pair 0))

theorem formed (xs : List (Row 1)) : edges.Emits (tape xs) (tape (gaps xs)) := by
  have h := paired (marked _ ![0,-1] xs _ RowFilter.negative)
    (marked _ ![0,1] xs _ RowFilter.positive)
  simp only [tape,items,gaps,EndCriterion.pairs,List.flatMap_map]
  exact chain h (crossed fields fields _ _
    (fun i j => frame (fields (combine i j))) (fun i j => RowCombine.paired _ _))

def constants := each (RowFilter.keep (RowFilter.zero 0) (RowCombine.single 0))

theorem kept (xs : List (Row 1)) : constants.Emits (tape xs) (tape (zeros xs)) := by
  simp only [tape,items,zeros,List.flatMap_map]
  exact RowFilter.filtered fields xs _ (fun i => frame (fields (lower i)))
    RowFilter.is_zero RowCombine.lowered

end FlatnessBits.EndTape
