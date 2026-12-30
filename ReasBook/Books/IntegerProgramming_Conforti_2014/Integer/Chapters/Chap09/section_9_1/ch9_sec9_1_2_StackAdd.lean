/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackStop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireJoin
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameAdder

/-! Follow the framed adder without reading a length or computing
a quadratic fuel. Exhaustion of the second word leads to rejection. -/
namespace FlatnessBits.StackAdd
open StackStop Binary
open FrameAdder (code)

private def start (c : Bool) : ℕ := if c then 1 else 0
private def forward (a c : Bool) : ℕ := if c then (if a then 6 else 5) else (if a then 5 else 4)
private def back (c : Bool) : ℕ := if c then 26 else 25
private def digit (a b c : Bool) : Bool := (a ^^ b) ^^ c
private def carry (a b c : Bool) : Bool := (a && b) || (c && (a || b))

private theorem restore (c : Bool) (xs zs ys acc : Bits)
    (h : Stops code ⟨start c, frame (xs.reverse ++ zs) ++ ys, [], acc⟩) :
    Stops code ⟨back c, frame zs ++ ys, xs, acc⟩ := by
  induction xs generalizing zs with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at h
    cases c <;> exact before rfl h
  | cons b xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have g := ih (b :: zs) h
    cases c <;> cases b <;> exact before rfl (before rfl (before rfl g))

private theorem transfer (a c : Bool) (xs zs ys acc : Bits)
    (h : ∀ b tail, ys = b :: tail →
      Stops code ⟨back (carry a b c), frame [] ++ tail, xs.reverse ++ zs, digit a b c :: acc⟩) :
    Stops code ⟨forward a c, frame xs ++ ys, zs, acc⟩ := by
  induction xs generalizing zs with
  | nil =>
    cases ys with
    | nil =>
      cases a <;> cases c <;> exact before rfl (before rfl (last rfl))
    | cons b ys =>
      have g := h b ys rfl
      simp only [List.reverse_nil, List.nil_append] at g
      cases a <;> cases b <;> cases c <;>
        exact before rfl (before rfl (before rfl (before rfl g)))
  | cons d xs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have g := ih (d :: zs) h
    cases a <;> cases c <;> cases d <;> exact before rfl (before rfl (before rfl g))

theorem halts (xs ys : Bits) : Stops code { left := frame xs ++ ys } := by
  suffices ∀ c acc, Stops code ⟨start c, frame xs ++ ys, [], acc⟩ from this false []
  intro c acc
  induction xs generalizing ys c acc with
  | nil => cases c <;> exact before rfl (last rfl)
  | cons a xs ih =>
    have g : Stops code ⟨forward a c, frame xs ++ ys, [], acc⟩ := by
      apply transfer
      intro b tail _
      rw [List.append_nil]
      apply restore
      rw [List.reverse_reverse, List.append_nil]
      exact ih _ _ _
    cases a <;> cases c <;> exact before rfl (before rfl g)

theorem assembled (xs ys : Bits) :
    Stops code { left := (WireJoin.assemble xs ys).1 } := by
  rw [WireJoin.assemble_eq, QueueOutput.assembled]
  exact halts xs ys

def add (xs ys : Bits) : Option (Bits × ℕ) := do
  let a := WireJoin.assemble xs ys
  let (out, t) ← StackStop.run code a.1 (assembled xs ys)
  return (out, a.2 + t)

theorem execution (w : ℕ) (x y : ℤ) :
    add (word w x) (word w y) =
      some (word w (x + y), 7 * w + 2 * w + 8 + FrameAdder.budget w) := by
  have h : FlatnessBits.run code (WireJoin.assemble (word w x) (word w y)).1
      (FrameAdder.budget w) = some (word w (x + y), FrameAdder.budget w) := by
    rw [WireJoin.assemble_eq, QueueOutput.assembled]
    have he := FrameAdder.add_word w x y
    unfold FrameAdder.add at he
    rw [word_length] at he
    exact he
  simp only [add, StackStop.agrees _ h, Option.bind_eq_bind, Option.bind_some]
  rw [WireJoin.assemble_eq, QueueOutput.assembled, word_length, word_length]
  rfl

end FlatnessBits.StackAdd
