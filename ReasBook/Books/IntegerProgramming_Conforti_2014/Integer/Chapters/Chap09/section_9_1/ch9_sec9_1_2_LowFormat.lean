/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowField

namespace FlatnessBits.LowField
open Binary Polynomial
open ProgramChain (Steps step stop join)
open MagnitudeStream (Field output)
open ChildFormat (Row cell marks split_frame)

theorem payload (xs tail acc : Bits) :
    Steps code ⟨29, frame xs ++ tail, [], acc⟩
      ⟨0, tail, [], (frame (frame xs)).reverse ++ acc⟩ (6*xs.length+4) := by
  induction xs generalizing acc with
  | nil => exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop)))
  | cons b xs ih =>
    have h : Steps code ⟨29, frame (b::xs) ++ tail, [], acc⟩
        ⟨29, frame xs ++ tail, [], b::true::true::true::acc⟩ 6 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl
        (step rfl rfl (step rfl rfl (step rfl rfl stop)))))
    rw [List.length_cons, show 6*(xs.length+1)+4 = 6+(6*xs.length+4) by omega]
    simpa [frame] using join h (ih _)

theorem optional (e : Option Bits) (tail acc : Bits) :
    Steps code ⟨0, false::true::(ResidualFrame.pack e ++ tail), [], acc⟩
      ⟨0, tail, [], (frame (ResidualFrame.pack e)).reverse ++ acc⟩
      (3*(ResidualFrame.pack e).length+3) := by
  have h : Steps code ⟨0, false::true::(ResidualFrame.pack e ++ tail), [], acc⟩
      ⟨29, frame (e.getD []) ++ tail, [], e.isSome::true::acc⟩ 5 := by
    cases e <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))
  rw [show 3*(ResidualFrame.pack e).length+3 = 5+(6*(e.getD []).length+4) by
    simp only [ResidualFrame.pack, List.length_cons, SystemFrames.frame_length];omega]
  simpa only [ResidualFrame.pack, frame, List.reverse_cons, List.append_assoc, List.singleton_append]
    using join h (payload _ _ _)

def source (r : Row) :=
  r.header.flatMap token ++ [false, false] ++ r.path.flatMap token ++
    [false, true] ++ ResidualFrame.pack r.extra

def charge (r : Row) :=
  (r.header.map ticks).sum+3+(r.path.map ticks).sum+(3*(ResidualFrame.pack r.extra).length+3)

theorem field_end (tail acc : Bits) :
    Steps code ⟨0, false::false::tail, [], acc⟩ ⟨0, tail, [], false::acc⟩ 3 :=
  step rfl rfl (step rfl rfl (step rfl rfl stop))

theorem format (r : Row) (tail acc : Bits) :
    Steps code ⟨0, source r ++ tail, [], acc⟩
      ⟨0, tail, [], (ChildStream.pack (cell r)).reverse ++ acc⟩ (charge r) := by
  let last := false::true::(ResidualFrame.pack r.extra ++ tail)
  let rest := r.path.flatMap token ++ last
  let a := (marks (r.header.flatMap output)).reverse ++ acc
  have h := numbers r.header (false::false::rest) acc
  have j := field_end rest a
  have g := numbers r.path last (false::a)
  have l := optional r.extra tail ((marks (r.path.flatMap output)).reverse ++ false::a)
  rw [ChildStream.pack, cell]
  dsimp only
  rw [split_frame, show frame (r.header.flatMap output) =
    marks (r.header.flatMap output) ++ [false] from FramePair.frame_eq _]
  simpa only [charge, source, a, last, rest, List.reverse_cons, List.reverse_append, List.reverse_singleton,
    List.append_assoc, List.cons_append, List.nil_append, List.singleton_append]
    using join (join (join h j) g) l

theorem stream (rs : List Row) (acc : Bits) :
    execute code ((rs.map charge).sum+2) ⟨0, rs.flatMap source, [], acc⟩ =
      some (acc.reverse ++ (rs.map cell).flatMap ChildStream.pack, (rs.map charge).sum+2) := by
  induction rs generalizing acc with
  | nil => simp only [List.map_nil, List.flatMap_nil, List.append_nil];rfl
  | cons a rs ih =>
    rw [List.map_cons, List.sum_cons, show charge a+(rs.map charge).sum+2 =
      (rs.map charge).sum+2+charge a by omega]
    simpa [List.append_assoc] using format a (rs.flatMap source) acc (ih _)

theorem bound (fs : List Field) : (fs.map ticks).sum ≤ 4*(fs.flatMap token).length := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    have h : ticks a ≤ 4*(token a).length := by
      cases a with
      | sign b => cases b <;> decide
      | mag x p =>
        have hc := List.count_le_length (a := false) (l := x.bits)
        rw [Nat.size_eq_bits_len] at hc
        simp only [ticks, token, List.length_cons, SystemFrames.frame_length, word_length]
        omega
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    omega

theorem size (r : Row) : (source r).length = (ChildFormat.source r).length := by
  simp only [source, ChildFormat.source, List.length_append, token_size]

theorem linear (rs : List Row) : (rs.map charge).sum ≤ 4*(rs.flatMap source).length := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    have h := bound a.header
    have g := bound a.path
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      charge, source, List.length_cons, List.length_nil]
    omega

def machine : BitRoutine := ⟨code, fun l ↦ 4*l+2, 4*X+2, fun _ ↦ by simp⟩

theorem emits (rs : List Row) :
    machine.Emits (rs.flatMap source) ((rs.map cell).flatMap ChildStream.pack) :=
  ⟨_, run_mono (show run code _ _ = _ from stream rs []) (Nat.add_le_add_right (linear rs) 2)⟩

theorem exact_cost (rs : List Row) :
    IndexedCode.compute machine (rs.flatMap source) =
      some ((rs.map cell).flatMap ChildStream.pack, (rs.map charge).sum+2) := by
  rw [IndexedCode.compute, IndexedCode.exact_run]
  exact run_mono (show run code _ _ = _ from stream rs []) (Nat.add_le_add_right (linear rs) 2)

end FlatnessBits.LowField
