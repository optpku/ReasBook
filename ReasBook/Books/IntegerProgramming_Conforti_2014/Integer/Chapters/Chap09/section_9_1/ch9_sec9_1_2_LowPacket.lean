/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowFormat

namespace FlatnessBits.LowPacket
open Binary BranchTape ChildPacket
open ChildBatch (assembled)
variable {d : ℕ}

/-- At the interface a single bit string suffices. Rows, padding
widths and the parent are not parameters of this program. -/
def raw (rs : Queue d) := (rs.map row).flatMap LowField.source
def input (p : Bits) (rs : Queue d) := frame p ++ raw rs
def routine := LowField.machine.tail.seq ChildStream.machine
def machine (k : ℕ) := routine.seq (QueueReturn.machine k)

theorem size_raw (rs : Queue d) : (raw rs).length = (rawRows rs).length := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [raw, rawRows, List.map_cons, List.flatMap_cons, List.length_append, LowField.size] at *
    omega

theorem size (p : Bits) (rs : Queue d) (h : rs = [] → p = []) :
    (input p rs).length ≤ 8*(assembled p rs).length+1 := by
  rw [input, List.length_append, size_raw, ← List.length_append]
  exact ChildPacket.size p rs h

theorem written (p : Bits) (rs : Queue d) :
    routine.Emits (input p rs) (assembled p rs) :=
  BitRoutine.chain (BitRoutine.second p (LowField.emits (rs.map row)))
    (ChildStream.emits p (cells rs))

theorem attached {k : ℕ} (p : LiftPath.Path d k) (rs : Queue d) :
    routine.Emits (input (ResidualPath.encode p) rs)
      (ResidualStorage.encode (rs.map (PathJoin.attach p))) := by
  rw [← ChildPacket.attached]
  exact written _ _

theorem emitted {d k : ℕ} (p : Bits) (rs : Queue d) (h : PackedLeaf.Valid k (assembled p rs)) :
    ∃ y t, FrameCursor.scan k (assembled p rs) h = some (y, t) ∧
      (machine k).Emits (input p rs) (QueueReturn.wire (PackedLeaf.package (assembled p rs) y)) := by
  obtain ⟨ts, he⟩ := h
  obtain ⟨y, t, hs, hq⟩ := QueueReturn.emitted ts ⟨ts, rfl⟩
  refine ⟨y, t, ?_, BitRoutine.chain (written p rs) ?_⟩
  · have e : ∀ (xs : Bits) (hx : PackedLeaf.Valid k xs), xs = ResidualStorage.encode ts →
        FrameCursor.scan k xs hx = some (y, t) := by rintro _ _ rfl; exact hs
    exact e _ _ he
  · change (QueueReturn.machine k).Emits (assembled p rs) _
    rw [he]
    exact hq

end FlatnessBits.LowPacket
