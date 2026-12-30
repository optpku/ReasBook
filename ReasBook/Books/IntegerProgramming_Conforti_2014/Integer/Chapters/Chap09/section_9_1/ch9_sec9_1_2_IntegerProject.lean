/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowFilter

namespace FlatnessBits.IntegerProject
open Binary BitRoutine IntegerRows ScaledInequality IntegerElim
open RowFilter (keep filtered)
open RowProduct (items pairs mark packed cross crossed)
open RecordBroadcast (each)
open DescentPacket (wrap framed)
open OperandBundle (fork paired)
open GraphJoin (together concat)
variable {n : ℕ} {s : Projection.System (n+1)} {v : Fin s.m → Row (n+1)}

def select (test : BitRoutine) := (each (keep test (wrap false))).seq mark

theorem selected (a : Fin s.m → Bool) {test : BitRoutine}
    (h : ∀ i, test.Emits (fields (v i)) [a i]) :
    (select test).Emits (table v)
      (PortBatch.pack (pairs (fun i => fields (v i)) ((List.finRange s.m).filter a))) :=
  chain (filtered _ _ a _ h (fun i => framed _)) (packed _ _)

def pairRows (n : ℕ) :=
  (fork (select (RowFilter.neg n)) (select (RowFilter.pos n))).seq (cross (RowCombine.pair n))

def step (n : ℕ) :=
  together (pairRows n) (each (keep (RowFilter.zero n) (RowCombine.single n)))

theorem projected (h : Represents s v) :
    (step n).Emits (table v) (table (reduced s v)) := by
  let z := fun i => fields (v i)
  let lt := fun i => decide (s.A i (Fin.last n) < 0)
  let gt := fun i => decide (0 < s.A i (Fin.last n))
  let eq := fun i => decide (s.A i (Fin.last n) = 0)
  have hl (i) : (RowFilter.neg n).Emits (z i) [lt i] := by
    simpa only [z,lt,(sign h i).2.1] using RowFilter.negative (v i)
  have hg (i) : (RowFilter.pos n).Emits (z i) [gt i] := by
    simpa only [z,gt,(sign h i).1] using RowFilter.positive (v i)
  have hz (i) : (RowFilter.zero n).Emits (z i) [eq i] := by
    simpa only [z,eq,(sign h i).2.2] using RowFilter.is_zero (v i)
  have p := paired (selected (s := s) (v := v) lt hl) (selected (s := s) (v := v) gt hg)
  have hp := chain p (crossed z z _ _
    (fun i j => frame (fields (combine (v i) (v j)))) (fun i j => RowCombine.paired _ _))
  have hs := filtered z (List.finRange s.m) eq (fun i => frame (fields (lower (v i))))
    hz (fun i => RowCombine.lowered _)
  rw [ordered,Projection.rows,List.flatMap_append,List.flatMap_map,List.flatMap_map]
  exact concat hp hs

def first : ℕ → BitRoutine
  | 0 => MatrixCommit.copyBits
  | d+1 => (step (d+1)).seq (first d)

theorem remaining (h : Represents s v) :
    ∃ w, Represents (Projection.first s) w ∧ (first n).Emits (table v) (table w) := by
  induction n with
  | zero => exact ⟨v,h,MatrixCommit.copy_spec _⟩
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih (represents h)
    exact ⟨w,hw,chain (projected h) he⟩

def routine (n : ℕ) := (IntegerRows.encode (n+1)).seq (first n)

theorem eliminates (s : Projection.System (n+1)) :
    ∃ w, Represents (Projection.first s) w ∧
      (routine n).Emits (system s.A s.b) (table w) := by
  obtain ⟨v,hv,he⟩ := start s
  obtain ⟨w,hw,hf⟩ := remaining hv
  exact ⟨w,hw,chain he hf⟩

end FlatnessBits.IntegerProject
