/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildPacket

/-! Actual preparation of the packet. The inputs at the numeric
boundary are signs and little-endian magnitude words. Reversal,
escaping, all delimiters and all joins are metered here. -/
namespace FlatnessBits.ChildPrep
open Binary Polynomial QueueBuild
open QueueFields (Output)
open MagnitudeStream (Field)
open ChildFormat (Row token)

def number : Field → Output
  | .sign b => RoutineRun.attach [true, true, b] []
  | .mag a p =>
    let r := WireJoin.move (word (a.size+p) a) [] 0
    let x := WireJoin.enclose r.1 [] r.2
    let y := RoutineRun.attach [true, false] x.1
    (y.1, x.2+y.2)

theorem numeric (x : Field) : Writes (number x) (token x) (6*X) := by
  cases x with
  | sign b =>
    refine ⟨5, ?_, ?_⟩
    · simp [number, RoutineRun.attached, token, MagnitudeStream.raw]
    · simp [token, MagnitudeStream.raw]
  | mag a p =>
    simp only [Writes, number, WireJoin.move_eq, WireJoin.enclose_eq, RoutineRun.attached,
      List.append_nil, List.reverse_nil, List.nil_append, List.cons_append, token, MagnitudeStream.raw,
      List.length_cons, List.length_nil, List.length_reverse, SystemFrames.frame_length, word_length,
      eval_mul, eval_ofNat, eval_X]
    exact ⟨_, rfl, by omega⟩

def fields (fs : List Field) := WireWriter.collect number fs

theorem emitted (fs : List Field) :
    Writes (fields fs) (fs.flatMap token) (limit (6*X)) := by
  rw [fields, WireWriter.collect_eq]
  exact writes number token numeric (fun _ ↦ List.cons_ne_nil _ _) fs

def mark (b : Bool) := RoutineRun.attach [false, b] []

theorem marked (b : Bool) : Writes (mark b) [false, b] 4 := by
  exact ⟨4, by simp [mark, RoutineRun.attached], by simp⟩

def row (r : Row) :=
  WireWriter.join (WireWriter.join (WireWriter.join (WireWriter.join
    (fields r.header) (mark false)) (fields r.path)) (mark true)) (WireWriter.ellipsoid r.extra)

noncomputable def rowBound :=
  pair (pair (pair (pair (limit (6*X)) 4) (limit (6*X))) 4) (4*X)

theorem formatted (r : Row) : Writes (row r) (ChildFormat.source r) rowBound := by
  simp only [row, WireWriter.join_eq, WireWriter.ellipsoid_eq]
  exact combine (combine (combine (combine (emitted _) (marked _)) (emitted _)) (marked _))
    (QueueOutput.field_bound _)

def rows {k : ℕ} (rs : BranchTape.Queue k) :=
  WireWriter.collect (fun r ↦ row (ChildPacket.row r)) rs

theorem prepared {k : ℕ} (rs : BranchTape.Queue k) :
    Writes (rows rs) (ChildPacket.rawRows rs) (limit rowBound) := by
  rw [rows, WireWriter.collect_eq, ChildPacket.rawRows, List.flatMap_map]
  apply writes _ _ (fun r ↦ formatted (ChildPacket.row r))
  intro r
  simp [ChildFormat.source]

end FlatnessBits.ChildPrep
