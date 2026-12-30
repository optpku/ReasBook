/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TransferLedger

/-! Insert a saved path between the system and the remainder of each
child record. The only input is a framed path and a stream of pairs of
frames. Neither dimensions nor a record count are program parameters. -/
namespace FlatnessBits.ChildStream
open Binary ProgramChain

def code : Program :=
  [.pop false 24 4 1, .pop false 24 2 3, .push true false 0, .push true true 0,
   .pop false 23 8 5, .pop false 24 6 7, .emit false 4, .emit true 4,
   .push false false 9, .pop true 13 10 11, .push false false 12, .push false true 12,
   .push false true 9, .pop false 24 19 14, .pop false 24 15 16,
   .emit false 17, .emit true 18, .push true false 13, .push true true 13,
   .pop false 24 4 20, .pop false 24 21 22, .emit false 19, .emit true 19, .halt]

theorem load (xs tail r : Bits) :
    Steps code ⟨0, frame xs ++ tail, r, []⟩ ⟨4, tail, xs.reverse ++ r, []⟩
      (3*xs.length+1) := by
  induction xs generalizing r with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    have h : Steps code ⟨0, true::b::(frame xs ++ tail), r, []⟩
        ⟨0, frame xs ++ tail, b::r, []⟩ 3 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [List.length_cons, show 3*(xs.length+1)+1 = 3+(3*xs.length+1) by omega]
    simpa [frame] using join h (ih _)

theorem copy (xs tail r acc : Bits) (a b : ℕ) (h : (a = 4 ∧ b = 8) ∨ (a = 19 ∧ b = 4)) :
    Steps code ⟨a, frame xs ++ tail, r, acc⟩ ⟨b, tail, r, xs.reverse ++ acc⟩
      (3*xs.length+1) := by
  induction xs generalizing acc with
  | nil => rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> exact step rfl rfl stop
  | cons x xs ih =>
    have hs : Steps code ⟨a, true::x::(frame xs ++ tail), r, acc⟩
        ⟨a, frame xs ++ tail, r, x::acc⟩ 3 := by
      rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> cases x <;>
        exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [List.length_cons, show 3*(xs.length+1)+1 = 3+(3*xs.length+1) by omega]
    simpa [frame] using join hs (ih _)

/-- The sentinel protects the as yet unread payload on the left stack. -/
theorem spill (xs tail acc ys : Bits) :
    Steps code ⟨9, frame ys ++ tail, xs, acc⟩
      ⟨13, frame (xs.reverse ++ ys) ++ tail, [], acc⟩ (3*xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact step rfl rfl stop
  | cons x xs ih =>
    have h : Steps code ⟨9, frame ys ++ tail, x::xs, acc⟩
        ⟨9, frame (x::ys) ++ tail, xs, acc⟩ 3 := by
      cases x <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [List.length_cons, show 3*(xs.length+1)+1 = 3+(3*xs.length+1) by omega]
    simpa using join h (ih _)

/-- Each bit is emitted and put back on the right for the next child. -/
theorem restore (xs tail r acc : Bits) :
    Steps code ⟨13, frame xs ++ tail, r, acc⟩
      ⟨19, tail, xs.reverse ++ r, xs.reverse ++ acc⟩ (4*xs.length+1) := by
  induction xs generalizing r acc with
  | nil => exact step rfl rfl stop
  | cons x xs ih =>
    have h : Steps code ⟨13, true::x::(frame xs ++ tail), r, acc⟩
        ⟨13, frame xs ++ tail, x::r, x::acc⟩ 4 := by
      cases x <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop)))
    rw [List.length_cons, show 4*(xs.length+1)+1 = 4+(4*xs.length+1) by omega]
    simpa [frame] using join h (ih _ _)

theorem insert (xs tail acc : Bits) :
    Steps code ⟨8, tail, xs.reverse, acc⟩
      ⟨19, tail, xs.reverse, xs.reverse ++ acc⟩ (7*xs.length+3) := by
  have h : Steps code ⟨8, tail, xs.reverse, acc⟩
      ⟨9, frame [] ++ tail, xs.reverse, acc⟩ 1 := step rfl rfl stop
  have e := spill xs.reverse tail acc []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at e
  rw [show 7*xs.length+3 = 1+(3*xs.length+1)+(4*xs.length+1) by omega]
  simpa using join (join h e) (restore xs tail [] acc)

end FlatnessBits.ChildStream

namespace FlatnessBits.ChildStream
open Binary ProgramChain Polynomial

abbrev Cell := Bits × Bits
def pack (a : Cell) := frame a.1 ++ frame a.2
def emit (p : Bits) (a : Cell) := a.1 ++ p ++ a.2
def ticks (p : Bits) (a : Cell) := 3*(a.1.length+a.2.length)+7*p.length+5
def word (p : Bits) (rs : List Cell) := frame p ++ rs.flatMap pack
def cost (p : Bits) (rs : List Cell) := 3*p.length+3+(rs.map (ticks p)).sum

theorem cell (p : Bits) (a : Cell) (tail acc : Bits) :
    Steps code ⟨4, pack a ++ tail, p.reverse, acc⟩
      ⟨4, tail, p.reverse, (emit p a).reverse ++ acc⟩ (ticks p a) := by
  have h := copy a.1 (frame a.2 ++ tail) p.reverse acc 4 8 (.inl ⟨rfl, rfl⟩)
  have g := insert p (frame a.2 ++ tail) (a.1.reverse ++ acc)
  have e := copy a.2 tail p.reverse (p.reverse ++ (a.1.reverse ++ acc)) 19 4 (.inr ⟨rfl, rfl⟩)
  rw [show ticks p a = 3*a.1.length+1+(7*p.length+3)+(3*a.2.length+1) by unfold ticks; omega]
  simpa only [pack, emit, List.append_assoc, List.reverse_append] using join (join h g) e

theorem records (p : Bits) (rs : List Cell) (acc : Bits) :
    execute code ((rs.map (ticks p)).sum+2) ⟨4, rs.flatMap pack, p.reverse, acc⟩ =
      some (acc.reverse ++ rs.flatMap (emit p), (rs.map (ticks p)).sum+2) := by
  induction rs generalizing acc with
  | nil => rw [List.flatMap_nil, List.flatMap_nil, List.append_nil];rfl
  | cons a rs ih =>
    have h := cell p a (rs.flatMap pack) acc (ih _)
    rw [List.map_cons, List.sum_cons, show ticks p a+(rs.map (ticks p)).sum+2 =
      (rs.map (ticks p)).sum+2+ticks p a by omega]
    simpa [List.append_assoc] using h

theorem execution (p : Bits) (rs : List Cell) :
    run code (word p rs) (cost p rs) = some (rs.flatMap (emit p), cost p rs) := by
  have h := load p (rs.flatMap pack) []
  rw [List.append_nil] at h
  rw [cost, show 3*p.length+3+(rs.map (ticks p)).sum =
    (rs.map (ticks p)).sum+2+(3*p.length+1) by omega]
  exact h (records p rs [])

theorem count (p : Bits) (rs : List Cell) :
    (rs.map (ticks p)).sum = 3*(rs.flatMap (emit p)).length+(4*p.length+5)*rs.length ∧
    (rs.flatMap pack).length + 2*p.length*rs.length = 2*(rs.flatMap (emit p)).length + 2*rs.length ∧
    (rs.map (ticks p)).sum ≤ (7*p.length+5)*(rs.flatMap pack).length := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    have ht := Nat.mul_le_mul_left (7*p.length+5)
      (show a.1.length+a.2.length+1 ≤ (pack a).length by
        simp only [pack, List.length_append, SystemFrames.frame_length];omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    have he := Nat.mul_le_mul_right (a.1.length+a.2.length) (show 3 ≤ 7*p.length+5 by omega)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_cons, List.length_append,
      Nat.mul_succ, Nat.mul_add] at *
    simp only [pack, emit, ticks, List.length_append, SystemFrames.frame_length] at *
    omega

def machine : BitRoutine :=
  ⟨code, fun l ↦ 3*l+3+(7*l+5)*l, 3*X+3+(7*X+5)*X, fun l ↦ by simp⟩

theorem budget (p : Bits) (rs : List Cell) : cost p rs ≤ machine.fuel (word p rs).length := by
  let l := (word p rs).length
  have hl : l = 2*p.length+1+(rs.flatMap pack).length := by
    simp [l, word, SystemFrames.frame_length]
  have h := (count p rs).2.2.trans (Nat.mul_le_mul (show 7*p.length+5 ≤ 7*l+5 by omega)
    (show (rs.flatMap pack).length ≤ l by omega))
  change 3*p.length+3+_ ≤ 3*l+3+(7*l+5)*l
  omega

theorem emits (p : Bits) (rs : List Cell) :
    machine.Emits (word p rs) (rs.flatMap (emit p)) :=
  ⟨_, run_mono (execution p rs) (budget p rs)⟩

end FlatnessBits.ChildStream
