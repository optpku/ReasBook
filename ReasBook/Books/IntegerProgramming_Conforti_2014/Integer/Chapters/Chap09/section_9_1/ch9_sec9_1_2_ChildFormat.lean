/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildStream

/-! Normalize a stream of padded, unsigned words and signs while
framing the two halves of each child. The optional bit payload is
escaped in place and is never interpreted as an integer. -/
namespace FlatnessBits.ChildFormat
open Binary ProgramChain
open MagnitudeStream (Field raw output)

def code : Program :=
  [.pop false 14 17 16, .pop false 35 8 2, .pop false 35 1 3, .push true true 4,
   .pop false 35 8 5, .pop false 35 6 3, .push true false 4, .emit true 18,
   .pop true 13 7 11, .emit true 19, .pop false 35 13 15, .emit true 20,
   .emit true 21, .emit true 22, .halt, .emit true 23,
   .pop false 35 1 10, .pop false 35 24 25, .emit true 9, .emit false 8,
   .emit true 12, .emit true 8, .emit false 0, .emit true 0,
   .emit false 0, .pop false 35 26 27, .emit true 28, .emit true 29,
   .emit false 30, .emit true 30, .pop false 35 31 32, .emit true 33,
   .emit true 34, .emit false 24, .emit true 25]

def marks (xs : Bits) := xs.flatMap fun b ↦ [true, b]

theorem drain (xs tail acc : Bits) :
    Steps code ⟨8, tail, xs, acc⟩ ⟨0, tail, [], (marks (frame xs)).reverse ++ acc⟩
      (5*xs.length+3) := by
  induction xs generalizing acc with
  | nil => exact step rfl rfl (step rfl rfl (step rfl rfl stop))
  | cons b xs ih =>
    have h : Steps code ⟨8, tail, b::xs, acc⟩ ⟨8, tail, xs, b::true::true::true::acc⟩ 5 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))
    rw [List.length_cons, show 5*(xs.length+1)+3 = 5+(5*xs.length+3) by omega]
    simpa [frame, marks] using join h (ih _)

theorem load (xs tail stack acc : Bits) :
    Steps code ⟨4, frame xs ++ tail, stack, acc⟩
      ⟨8, tail, xs.reverse ++ stack, acc⟩ (3*xs.length+1) := by
  induction xs generalizing stack with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    have h : Steps code ⟨4, frame (b::xs) ++ tail, stack, acc⟩
        ⟨4, frame xs ++ tail, b::stack, acc⟩ 3 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [List.length_cons, show 3*(xs.length+1)+1 = 3+(3*xs.length+1) by omega]
    simpa using join h (ih _)

theorem skip (a p : ℕ) (tail acc : Bits) :
    Steps code ⟨1, frame (List.replicate p false ++ a.bits.reverse) ++ tail, [], acc⟩
      ⟨8, tail, a.bits, acc⟩ (3*a.size+1+2*p) := by
  induction p with
  | zero =>
    have hl := load a.bits.reverse tail [] acc
    rw [List.reverse_reverse, List.append_nil, List.length_reverse, Nat.size_eq_bits_len] at hl
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.add_zero]
    intro f c o h
    have he := hl h
    simp only [← Nat.add_assoc] at he ⊢
    rcases EmitNatural.leading a with e | ⟨xs, e⟩
    · rw [e] at he ⊢
      exact he
    · rw [e] at he ⊢
      generalize f + 3*a.size = k at he ⊢
      cases k <;> exact he
  | succ p ih =>
    have h : Steps code
        ⟨1, frame (List.replicate (p+1) false ++ a.bits.reverse) ++ tail, [], acc⟩
        ⟨1, frame (List.replicate p false ++ a.bits.reverse) ++ tail, [], acc⟩ 2 := by
      rw [List.replicate_succ]
      exact step rfl rfl (step rfl rfl stop)
    rw [show 3*a.size+1+2*(p+1) = 2+(3*a.size+1+2*p) by omega]
    exact join h ih

def token (x : Field) := true :: raw x
def ticks : Field → ℕ
  | .sign _ => 5
  | .mag a p => 8*a.size+2*p+6

theorem number (x : Field) (tail acc : Bits) :
    Steps code ⟨0, token x ++ tail, [], acc⟩
      ⟨0, tail, [], (marks (output x)).reverse ++ acc⟩ (ticks x) := by
  cases x with
  | sign b =>
    cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))
  | mag a p =>
    have h : Steps code ⟨0, token (.mag a p) ++ tail, [], acc⟩
        ⟨1, frame (List.replicate p false ++ a.bits.reverse) ++ tail, [], acc⟩ 2 := by
      rw [token, raw, EmitNatural.padded, List.reverse_append, List.reverse_replicate]
      exact step rfl rfl (step rfl rfl stop)
    have d := drain a.bits tail acc
    rw [Nat.size_eq_bits_len] at d
    rw [ticks, output, FramePair.natural_frame,
      show 8*a.size+2*p+6 = 2+((3*a.size+1+2*p)+(5*a.size+3)) by omega]
    exact join h (join (skip a p tail acc) d)

theorem numbers (fs : List Field) (tail acc : Bits) :
    Steps code ⟨0, fs.flatMap token ++ tail, [], acc⟩
      ⟨0, tail, [], (marks (fs.flatMap output)).reverse ++ acc⟩ (fs.map ticks).sum := by
  induction fs generalizing acc with
  | nil => exact stop
  | cons a fs ih =>
    rw [List.map_cons, List.sum_cons]
    simpa [marks, List.append_assoc] using join (number a (fs.flatMap token ++ tail) acc) (ih _)

end FlatnessBits.ChildFormat

namespace FlatnessBits.ChildFormat
open Binary ProgramChain Polynomial
open MagnitudeStream (Field raw output)

theorem payload (xs tail acc : Bits) :
    Steps code ⟨30, frame xs ++ tail, [], acc⟩
      ⟨0, tail, [], (frame (frame xs)).reverse ++ acc⟩ (6*xs.length+4) := by
  induction xs generalizing acc with
  | nil => exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop)))
  | cons b xs ih =>
    have h : Steps code ⟨30, frame (b::xs) ++ tail, [], acc⟩
        ⟨30, frame xs ++ tail, [], b::true::true::true::acc⟩ 6 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl
        (step rfl rfl (step rfl rfl (step rfl rfl stop)))))
    rw [List.length_cons, show 6*(xs.length+1)+4 = 6+(6*xs.length+4) by omega]
    simpa [frame] using join h (ih _)

theorem optional (e : Option Bits) (tail acc : Bits) :
    Steps code ⟨0, false::true::(ResidualFrame.pack e ++ tail), [], acc⟩
      ⟨0, tail, [], (frame (ResidualFrame.pack e)).reverse ++ acc⟩
      (3*(ResidualFrame.pack e).length+3) := by
  have h : Steps code ⟨0, false::true::(ResidualFrame.pack e ++ tail), [], acc⟩
      ⟨30, frame (e.getD []) ++ tail, [], e.isSome::true::acc⟩ 5 := by
    cases e <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))
  rw [show 3*(ResidualFrame.pack e).length+3 = 5+(6*(e.getD []).length+4) by
    simp only [ResidualFrame.pack, List.length_cons, SystemFrames.frame_length];omega]
  simpa only [ResidualFrame.pack, frame, List.reverse_cons, List.append_assoc, List.singleton_append]
    using join h (payload _ _ _)

structure Row where
  header : List Field
  path : List Field
  extra : Option Bits

def source (r : Row) :=
  r.header.flatMap token ++ [false, false] ++ r.path.flatMap token ++
    [false, true] ++ ResidualFrame.pack r.extra

def cell (r : Row) : ChildStream.Cell :=
  (r.header.flatMap output, r.path.flatMap output ++ ResidualFrame.pack r.extra)

def charge (r : Row) :=
  (r.header.map ticks).sum+3+(r.path.map ticks).sum+(3*(ResidualFrame.pack r.extra).length+3)

theorem field_end (tail acc : Bits) :
    Steps code ⟨0, false::false::tail, [], acc⟩ ⟨0, tail, [], false::acc⟩ 3 :=
  step rfl rfl (step rfl rfl (step rfl rfl stop))

theorem split_frame (xs ys : Bits) : frame (xs ++ ys) = marks xs ++ frame ys := by
  simp [FramePair.frame_eq, marks, List.append_assoc]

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
        simp only [ticks, token, raw, List.length_cons, SystemFrames.frame_length, List.length_reverse,
          word_length];omega
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    omega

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

end FlatnessBits.ChildFormat
