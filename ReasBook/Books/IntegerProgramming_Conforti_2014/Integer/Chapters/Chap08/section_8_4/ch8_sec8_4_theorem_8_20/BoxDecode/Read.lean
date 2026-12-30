/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Wire
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Columns
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Extract

namespace CuttingStockProblem.Cells820.BoxDecode
open BitRun FlatnessBits

/-- The ruler is the list of widths already present in the input. Read
one extra coordinate for the slack, then keep only the pattern. The
certificate, not an unchecked input string, warrants nonnegative signs.
No decoding or re-encoding of a whole number in one step. -/
def read (widths : Vec) : Word → Work (Option (Option Vec))
  | [true] => pure (some none)
  | false::xs => do
    let t ← Writeback.coordinates ([] :: widths) xs
    match t with
    | (_::v,[]) => pure (some (some v))
    | _ => pure none
  | _ => pure none

private lemma work_eq {α : Type} {x : Work α} {a : α} {n : ℕ}
    (ho : x.out = a) (hs : x.steps = n) : x = ⟨a,n⟩ := by
  cases x
  cases ho
  cases hs
  rfl

open Writeback in
lemma coordinates_exact (w : Vec) (v : List ℕ) (h : w.length = v.length) :
    coordinates w (block v) =
      ⟨(rowBlock v,[]),(block v).length + 2 * v.length + 1⟩ := by
  induction v generalizing w with
  | nil => cases w <;> first | rfl | simp at h
  | cons n v ih =>
    cases w with
    | nil => simp at h
    | cons u us =>
      have hl : (packet n).length = 2*n.bits.length + 2 := by
        simp only [packet,integer,List.length_cons,natural_length,
          Int.natAbs_natCast,← Nat.size_eq_bits_len]
      rw [show block (n::v) = packet n ++ block v from rfl,
        coordinates,unsigned_spec]
      apply work_eq
      · simp only [bind_out,pure_out,ih us (by simpa using h)]
        rfl
      · simp only [bind_steps,pure_steps,ih us (by simpa using h),
          List.length_append,List.length_cons,hl]
        omega

variable {m : ℕ} (p : CuttingStockProblem m)

def row (s : p.Roll) : Vec := Packing.vec s.val

def reply : Option p.Roll → Word
  | none => [true]
  | some s => false :: FlatnessBits.vector (Windows.point p s)

lemma point_block (s : p.Roll) :
    FlatnessBits.vector (Windows.point p s) =
    Writeback.block (vec p s none :: List.ofFn s.val) := by
  have h : List.ofFn (Windows.point p s) =
      (vec p s none :: List.ofFn s.val).map (fun n : ℕ => (n : ℤ)) := by
    rw [List.ofFn_succ,List.map_cons,List.map_ofFn]
    rfl
  rw [FlatnessBits.vector,h,List.flatMap_map]
  rfl

/-- Exact cost, including the cons cells for all written bits and row
slots, and the discarded slack. The empty reply takes one transition. -/
theorem read_reply (widths : Vec) (hw : widths.length = m) (u : Option p.Roll) :
    read widths (reply p u) =
      ⟨some (u.map (row p)),(reply p u).length + u.toList.length * (2*m+4)⟩ := by
  cases u with
  | none => simp [reply,read]; rfl
  | some s =>
    rw [reply,read,point_block,coordinates_exact _ _ (by simp [hw])]
    apply work_eq
    · simp only [bind_out,Writeback.rowBlock,List.map_cons,List.map_ofFn]
      rfl
    · simp only [bind_steps,Writeback.rowBlock,List.map_cons,pure_steps,
        List.length_cons,List.length_ofFn,Option.toList_some,List.length_nil]
      omega

lemma parse_reply (a : Windows.Window p) {u : Option p.Roll}
    (ha : Windows.Answer p a u) : Windows.parse p a (reply p u) = some u := by
  cases u with
  | none => rfl
  | some s =>
    have hread : LegacyPolytope.readVector (m+1)
        (FlatnessBits.vector (Windows.point p s)) = some (Windows.point p s,[]) :=
      by simpa using LegacyPolytope.readVector_vector (Windows.point p s) []
    simp [reply,Windows.parse,hread,Windows.point_back p s a ha]

end CuttingStockProblem.Cells820.BoxDecode
