/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentRational
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ExactRounding

/-! The original inequalities occur only once at the start of the batch.
Each trial contains a proposed map, its inverse, center and row weights. -/
namespace FlatnessBits.MomentBatch
open Binary BitRoutine FieldOps FieldOffset Columns MomentCode
open DescentPacket (wrap framed)
open GraphJoin (concat erase together)
open RowProduct (items mark packed copies)
open RecordBroadcast (each)
open RowFilter (keep filtered)
attribute [local irreducible] MomentCode.routine JobProgram.machine mark RowFilter.keep
  RecordBroadcast.each
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

abbrev Candidate (m n : ℕ) := Shape n × Shape n × (Fin n → ℚ) × (Fin m → ℚ)
def weightData (w : Fin m → ℚ) := system (0 : Matrix (Fin m) (Fin 0) ℚ) w
def data (p : Candidate m n) :=
  frame (weightData p.2.2.2) ++ AxisProduct.packet p.1 p.2.2.1 p.2.1 p.2.2.1
def value (p : Candidate m n) := system p.1 p.2.2.1
def record (p : Candidate m n) := frame (system A b) ++ data p
def input (xs : List (Candidate m n)) := frame (system A b) ++ items data xs
def good (p : Candidate m n) := Moment.accepts p.2.2.2 A b p.1 p.2.1 p.2.2.1

def broadcast := mark.tail.seq JobProgram.machine
def test := MomentCode.move.seq MomentCode.routine
def write := drop.seq (drop.seq (peek.seq (wrap false)))
def valid := broadcast.seq (each (keep test write))
def scan := (together valid (erase.seq (wrap false))).seq peek

theorem spread (xs : List (Candidate m n)) :
    broadcast.Emits (input A b xs) (items (record A b) xs) :=
  chain (second _ (packed data xs)) (copies data xs _)

theorem tested (p : Candidate m n) : test.Emits (record A b p) [good A b p] :=
  chain (concat (chain (chain (dropped _ _) (peeked _ _)) (framed _))
    (second _ (dropped _ _))) (emitted A b p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem written (p : Candidate m n) : write.Emits (record A b p) (frame (value p)) :=
  chain (dropped _ _) (chain (dropped _ _) (chain (peeked _ _) (framed _)))

theorem accepted (xs : List (Candidate m n)) :
    valid.Emits (input A b xs) ((xs.filter (good A b)).flatMap (frame ∘ value)) :=
  chain (spread A b xs) (filtered (record A b) xs (good A b) (frame ∘ value)
    (tested A b) (written A b))

def output (xs : List (Candidate m n)) :=
  ((xs.filter (good A b)).head?.map value).getD []

theorem scanned (xs : List (Candidate m n)) :
    scan.Emits (input A b xs) (output A b xs) := by
  refine chain (concat (accepted A b xs) (chain (show erase.Emits (input A b xs) [] from
    ⟨1,rfl⟩) (framed []))) ?_
  unfold output
  cases xs.filter (good A b) with
  | nil => exact peeked [] []
  | cons p ps =>
    rw [List.flatMap_cons,List.append_assoc]
    exact peeked _ _

theorem valid_output {p : Candidate m n} (h : good A b p = true) :
    FrameRounding.Valid A b (value p) := by
  obtain ⟨hd,he,hi,ho⟩ := Moment.sandwich p.2.2.2 A b p.1 p.2.1 p.2.2.1 h
  refine ⟨Moment.outer p.1,p.2.2.1,hd,?_,ho,?_,?_⟩
  · rwa [he]
  · rw [he]; rfl
  · rw [he]
    exact SystemReader.decode_encode ⟨n,n,p.1,p.2.2.1⟩

end FlatnessBits.MomentBatch
