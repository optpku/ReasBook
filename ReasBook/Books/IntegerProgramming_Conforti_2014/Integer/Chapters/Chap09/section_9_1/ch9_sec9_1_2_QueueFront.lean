/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueDebit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadDigits

/-! Enter with the pending records on the left and the little-endian clock
on the right. A zero marker separates the queue from the borrow stack.
Emit a terminal bit, or a continuation bit followed by the decremented
clock, a delimiter and the row digits. An exhausted live queue fails. -/
namespace FlatnessBits.QueueFront
open ReadDigits (trace)

def code : Program :=
  [.pop false 3 1 2, .push false false 4, .push false true 4, .emit true 18,
   .emit false 5, .push false false 6,
   .pop true 20 7 8, .push false true 6, .pop false 20 10 9, .emit true 8,
   .emit false 11, .pop true 14 12 13, .emit false 11, .emit true 11,
   .emit true 15, .pop false 20 18 16, .pop false 20 17 19,
   .emit false 15, .halt, .emit true 15]

abbrev Result := Option (Bits × Bits × ℕ)
def add (k : ℕ) (v : Result) : Result := do
  let (a, x, t) ← v
  return (a, x, t + k)

def attach (pre : Bits) (v : Result) : Result := do
  let (a, x, t) ← v
  return (pre ++ a, x, t)

theorem plus (k l : ℕ) (v : Result) : add k (add l v) = add (l + k) v := by
  rcases v with _ | ⟨a, x, t⟩
  · rfl
  · simp [add, Nat.add_assoc]

private theorem prefix_add (p : Bits) (k : ℕ) (v : Result) :
    attach p (add k v) = add k (attach p v) := by
  rcases v with _ | ⟨a, x, t⟩ <;> rfl

private theorem digits (xs acc out : Bits) (f g : ℕ) :
    trace code (2 * xs.length + f) ⟨15, xs, [], acc ++ out⟩ =
      attach out.reverse (trace ReadDigits.code (2 * xs.length + g) ⟨3, xs, [], acc⟩) := by
  cases xs with
  | nil =>
    cases f with
    | zero => cases g with
      | zero => rfl
      | succ g => cases g <;> rfl
    | succ f =>
      cases g with
      | zero => cases f <;> rfl
      | succ g => cases g <;> cases f <;> rfl
  | cons b xs =>
    cases b with
    | false =>
      rw [List.length_cons, Nat.mul_succ, Nat.add_right_comm _ 2 f, Nat.add_right_comm _ 2 g]
      change some ((acc ++ out).reverse, xs, 2) = some (out.reverse ++ acc.reverse, xs, 2)
      rw [List.reverse_append]
    | true =>
      cases xs with
      | nil =>
        rw [show 2 * [true].length = 2 by rfl, Nat.add_comm 2 f, Nat.add_comm 2 g]
        cases f <;> cases g <;> rfl
      | cons b xs =>
        have lead (p : Bits) (g : ℕ) :
            trace code (g + 3) ⟨15, true :: b :: xs, [], p⟩ =
              add 1 (add 1 (add 1 (trace code g ⟨15, xs, [], b :: p⟩))) := by cases b <;> rfl
        have orig (g : ℕ) :
            trace ReadDigits.code (g + 3) ⟨3, true :: b :: xs, [], acc⟩ =
              add 1 (add 1 (add 1 (trace ReadDigits.code g ⟨3, xs, [], b :: acc⟩))) := by
          cases b <;> rfl
        rw [List.length_cons, List.length_cons,
          show 2 * (xs.length + 1 + 1) + f = 2 * xs.length + (f + 1) + 3 by omega,
          show 2 * (xs.length + 1 + 1) + g = 2 * xs.length + (g + 1) + 3 by omega, lead, orig]
        have ih := digits xs (b :: acc) out (f + 1) (g + 1)
        rw [List.cons_append] at ih
        rw [ih, prefix_add, prefix_add, prefix_add]
termination_by xs.length

def row (xs : Bits) := trace ReadDigits.code (2 * xs.length) ⟨3, xs, [], []⟩

private theorem copy (ys xs acc : Bits) (f : ℕ)
    (hf : 2 * ys.length + 2 + 2 * xs.length ≤ f) :
    trace code f ⟨11, xs, ys, acc⟩ =
      add (2 * ys.length + 2) (attach (acc.reverse ++ ys ++ [true]) (row xs)) := by
  induction ys generalizing acc f with
  | nil =>
    rw [List.length_nil] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = 2 * xs.length + g + 2 := ⟨f - (2 * xs.length + 2), by omega⟩
    change add 1 (add 1 (trace code (2 * xs.length + g) ⟨15, xs, [], true :: acc⟩)) = _
    have he := digits xs [] (true :: acc) g 0
    rw [List.nil_append, Nat.add_zero, List.reverse_cons] at he
    rw [he, plus, List.append_nil]
    rfl
  | cons b ys ih =>
    rw [List.length_cons] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have he : trace code (g + 2) ⟨11, xs, b :: ys, acc⟩ =
        add 1 (add 1 (trace code g ⟨11, xs, ys, b :: acc⟩)) := by cases b <;> rfl
    rw [he, ih _ _ (by omega), plus, plus, List.length_cons, List.reverse_cons,
      List.append_assoc acc.reverse [b] ys, List.singleton_append]
    congr 1

private theorem borrow (k : ℕ) (ys xs acc : Bits) (f : ℕ)
    (hf : 2 * ys.length + 2 * k + 4 + 2 * xs.length ≤ f) :
    trace code f ⟨8, List.replicate k true ++ false :: xs, ys, acc⟩ =
      add (2 * ys.length + 2 * k + 4)
        (attach (acc.reverse ++ List.replicate k true ++ false :: ys ++ [true]) (row xs)) := by
  induction k generalizing acc f with
  | zero =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    change add 1 (add 1 (trace code g ⟨11, xs, ys, false :: acc⟩)) = _
    rw [copy _ _ _ _ (by omega), plus, plus, List.reverse_cons,
      List.append_assoc acc.reverse [false] ys, List.singleton_append, List.replicate_zero,
      List.append_nil]
  | succ k ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    rw [List.replicate_succ, List.cons_append]
    change add 1 (add 1 (trace code g ⟨8, List.replicate k true ++ false :: xs, ys, true :: acc⟩)) = _
    rw [ih _ _ (by omega), plus, plus, List.reverse_cons,
      List.append_assoc acc.reverse [true] _, List.singleton_append]
    congr 1

private theorem scan (ys xs : Bits) (k f : ℕ)
    (hf : 4 * ys.length + 2 * k + 2 + 2 * xs.length ≤ f) :
    trace code f ⟨6, List.replicate k true ++ false :: xs, ys, [false]⟩ =
      (CounterBits.pred ys).bind fun zs ↦
        add (CounterProgram.charge ys k)
          (attach (false :: (List.replicate k true ++ zs ++ [true])) (row xs)) := by
  induction ys generalizing k f with
  | nil =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    rfl
  | cons b ys ih =>
    rw [List.length_cons] at hf
    cases b with
    | false =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      have he : trace code (g + 2) ⟨6, List.replicate k true ++ false :: xs, false :: ys, [false]⟩ =
          add 1 (add 1 (trace code g
            ⟨6, List.replicate (k + 1) true ++ false :: xs, ys, [false]⟩)) := by
        rw [List.replicate_succ]
        rfl
      rw [he, ih _ _ (by omega), CounterBits.pred, CounterProgram.charge, List.replicate_add]
      cases CounterBits.pred ys with
      | none => rfl
      | some z =>
        simp only [Option.bind_some, Option.map_some, plus, List.append_assoc,
          List.replicate_one, List.singleton_append]
    | true =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      change add 1 (trace code g ⟨8, List.replicate k true ++ false :: xs, ys, [false]⟩) = _
      rw [borrow _ _ _ _ _ (by omega), CounterBits.pred, CounterProgram.charge, plus]
      simp only [Option.bind_some, List.reverse_singleton, List.nil_append,
        List.cons_append]
      rw [show 2 * ys.length + 2 * k + 4 + 1 = 2 * ys.length + 5 + 2 * k by omega]

def fuel (ticks xs : Bits) := 4 * ticks.length + 6 + 2 * xs.length
def raw (ticks xs : Bits) := trace code (fuel ticks xs) ⟨0, xs, ticks, []⟩

theorem stop (ticks : Bits) : raw ticks [] = some ([true], [], 3) := by rfl

theorem live (ticks xs : Bits) (h : xs ≠ []) :
    raw ticks xs = (CounterBits.pred ticks).bind fun ys ↦
      add (4 + CounterProgram.cost ticks) (attach (false :: (ys ++ [true])) (row xs)) := by
  have he : raw ticks xs = add 1 (add 1 (add 1 (add 1
      (trace code (4 * ticks.length + 2 + 2 * xs.length) ⟨6, false :: xs, ticks, [false]⟩)))) := by
    unfold raw fuel
    rw [show 4 * ticks.length + 6 + 2 * xs.length = 4 * ticks.length + 2 + 2 * xs.length + 4 by omega]
    cases xs with
    | nil => contradiction
    | cons b _ => cases b <;> rfl
  have hs := scan ticks xs 0 (4 * ticks.length + 2 + 2 * xs.length) (by omega)
  simp only [List.replicate_zero, List.nil_append] at hs
  rw [he, hs]
  cases CounterBits.pred ticks with
  | none => rfl
  | some z =>
    simp only [Option.bind_some, plus, CounterProgram.cost]
    rw [Nat.add_comm 4]

/-- Splitting the output and folding the row digits are host operations. -/
def decode (ticks : Bits) (v : Result) : Option (Option (Bits × ℕ × Bits) × ℕ) := do
  let (flag :: payload, tail, t) ← v | none
  if flag then return (none, t)
  else
    let ys := payload.take ticks.length
    let true :: ds := payload.drop ticks.length | none
    return (some (ys, ds.foldr Nat.bit 0, tail), t)

def read (ticks xs : Bits) := decode ticks (raw ticks xs)

theorem empty (ticks : Bits) : read ticks [] = some (none, 3) := by
  simp [read, decode, stop]

theorem next (ticks xs : Bits) (h : xs ≠ []) :
    read ticks xs = (do
      let (ys, d) ← QueueDebit.debit ticks
      let (m, tail, t) ← ReadDigits.nat xs
      return (some (ys, m, tail), 4 + d + t)) := by
  unfold read decode
  rw [live ticks xs h, QueueDebit.result]
  cases he : CounterBits.pred ticks with
  | none => rfl
  | some ys =>
    have hl := (CounterBits.spec he).2
    unfold ReadDigits.nat
    unfold row
    cases hr : trace ReadDigits.code (2 * xs.length) ⟨3, xs, [], []⟩ with
    | none => rfl
    | some v =>
      obtain ⟨ds, tail, t⟩ := v
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, attach, add,
        Option.pure_def, List.cons_append, List.append_assoc, Bool.false_eq_true, if_false,
        ← hl, List.take_left, List.drop_left, List.nil_append]
      rw [Nat.add_comm t]

theorem measured {ticks ys : Bits} {d : ℕ}
    (h : QueueDebit.debit ticks = some (ys, d)) (m : ℕ) (tail : Bits) :
    read ticks (natural m ++ tail) = some (some (ys, m, tail), 4 + d + (3 * m.size + 2)) := by
  have hn : natural m ++ tail ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [List.length_append, natural_length, List.length_nil] at this
    omega
  rw [next ticks _ hn, h, ReadDigits.nat_spec]
  rfl

end FlatnessBits.QueueFront
