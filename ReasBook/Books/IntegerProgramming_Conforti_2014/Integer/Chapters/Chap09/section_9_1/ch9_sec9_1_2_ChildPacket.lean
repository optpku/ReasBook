/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildFormat

/-! Concrete source for a branch. The raw values use the existing
system layout, signed affine coordinates and a tagged optional payload.
The producer must still supply those raw fields. -/
namespace FlatnessBits.ChildPacket
open LiftPath BranchTape Binary SystemReader
open MagnitudeStream (Field output raw)
open ChildFormat (Row token)
variable {k n : ℕ}

def signed (z : ℤ) : List Field := [.sign (decide (z < 0)), .mag z.natAbs 0]

def row (r : Residual k) : Row :=
  ⟨SystemStream.layout r.s, (QueuePathWriter.fields r.path).flatMap signed, r.ellipsoid⟩

def cells (rs : Queue k) := (rs.map row).map ChildFormat.cell
def rawRows (rs : Queue k) := (rs.map row).flatMap ChildFormat.source

def input (p : Bits) (rs : Queue k) := frame p ++ rawRows rs

def machine := ChildFormat.machine.tail.seq ChildStream.machine

theorem cells_spec (r : Residual k) :
    ChildFormat.cell (row r) =
      (r.s.encode, ResidualPath.encode r.path ++ ResidualFrame.pack r.ellipsoid) := by
  have hs (z : ℤ) : (signed z).flatMap output = integer z := by
    simp [signed, output, integer]
  simp only [ChildFormat.cell, row, SystemStream.encoded, List.flatMap_assoc, hs, QueuePathWriter.data]

theorem written (p : Bits) (rs : Queue k) :
    machine.Emits (input p rs) ((cells rs).flatMap (ChildStream.emit p)) :=
  BitRoutine.chain (BitRoutine.second p (ChildFormat.emits (rs.map row)))
    (ChildStream.emits p (cells rs))

theorem records (rs : Queue k) :
    (cells rs).flatMap (ChildStream.emit []) = ResidualStorage.encode rs := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [cells, List.map_cons, List.flatMap_cons, cells_spec, ChildStream.emit,
      List.append_nil, ResidualStorage.encode, ResidualStorage.record, List.append_assoc] at ih ⊢
    rw [ih]

theorem attached (p : LiftPath.Path k n) (rs : Queue k) :
    (cells rs).flatMap (ChildStream.emit (ResidualPath.encode p)) =
      ResidualStorage.encode (rs.map (PathJoin.attach p)) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [cells, List.map_cons, List.flatMap_cons, cells_spec, ChildStream.emit,
      ResidualStorage.encode, ResidualStorage.record, PathJoin.attach, PathCarry.join,
      List.append_assoc] at ih ⊢
    rw [ih]

theorem token_length (fs : List Field) :
    (fs.flatMap token).length ≤ 2*(fs.flatMap raw).length := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    have h : 1 ≤ (raw a).length := by cases a <;> simp [raw]
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, token,
      List.length_cons]
    omega

theorem path_length (zs : List ℤ) :
    ((zs.flatMap signed).flatMap token).length ≤ 3*(zs.flatMap integer).length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.flatMap_cons, signed, List.cons_append,
      List.nil_append, token, raw, List.length_append, List.length_cons,
      SystemFrames.frame_length, List.length_reverse, word_length, integer, natural_length] at *
    omega

end FlatnessBits.ChildPacket

namespace FlatnessBits.ChildPacket
open LiftPath BranchTape Binary ChildFormat
variable {k : ℕ}

theorem size_row (r : Residual k) :
    (source (row r)).length ≤ 8*(ResidualStorage.record r).length := by
  have hh := token_length (SystemStream.layout r.s)
  have hu := SystemStream.input_size r.s
  unfold SystemStream.input at hu
  have hp := path_length (QueuePathWriter.fields r.path)
  rw [QueuePathWriter.data] at hp
  simp only [source, row, ResidualStorage.record, List.length_append, List.length_cons,
    List.length_nil, ResidualFrame.length]
  omega

theorem size_rows (rs : Queue k) :
    (rawRows rs).length ≤ 8*(ResidualStorage.encode rs).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have := size_row r
    simp only [rawRows, ResidualStorage.encode, List.map_cons, List.flatMap_cons, List.length_append] at ih ⊢
    omega

theorem growth (p : Bits) (rs : Queue k) :
    ((cells rs).flatMap (ChildStream.emit p)).length =
      (ResidualStorage.encode rs).length + rs.length*p.length := by
  induction rs with
  | nil => simp [cells, ResidualStorage.encode]
  | cons r rs ih =>
    simp only [cells, List.map_cons, List.flatMap_cons, cells_spec, ChildStream.emit,
      List.length_append, List.length_cons, Nat.succ_mul, ResidualStorage.encode,
      ResidualStorage.record] at ih ⊢
    omega

theorem size (p : Bits) (rs : Queue k) (h : rs = [] → p = []) :
    (input p rs).length ≤ 8*((cells rs).flatMap (ChildStream.emit p)).length+1 := by
  have hb : p.length ≤ rs.length*p.length := by
    cases rs with
    | nil => rw [h rfl];simp
    | cons r rs => rw [List.length_cons, Nat.succ_mul];omega
  rw [input, List.length_append, SystemFrames.frame_length, growth]
  have := size_rows rs
  omega

end FlatnessBits.ChildPacket
