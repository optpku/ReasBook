/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackFrames
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueFields

/-! Send a sequence of fields to a common reversed output stack.
The new field is consumed once. Earlier fields are never traversed. -/
namespace FlatnessBits.StackAppend
open ProgramChain StackFrames

abbrev Writer := Bits → Option (Bits × ℕ)

def push : Bits → Bits → ℕ → Bits × ℕ
  | [], acc, t => (acc, t + 2)
  | b :: bs, acc, t => push bs (b :: acc) (t + 2)

theorem push_eq (xs acc : Bits) (t : ℕ) :
    push xs acc t = (xs.reverse ++ acc, t + (2 * xs.length + 2)) := by
  induction xs generalizing acc t with
  | nil => simp [push]
  | cons b bs ih =>
    rw [push, ih, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    omega

/-- The append loop runs from the second input of the queue writer.
The field count includes the empty-stack test and the halt. -/
theorem machine (xs acc : Bits) :
    execute QueueFields.code (2 * xs.length + 2) ⟨3, [], xs, acc⟩ =
      some ((push xs acc 0).1.reverse, (push xs acc 0).2) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    have h : Steps QueueFields.code ⟨3, [], b :: bs, acc⟩ ⟨3, [], bs, b :: acc⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons, show 2 * (bs.length + 1) + 2 = 2 * bs.length + 2 + 2 by omega]
    have he := h (ih (b :: acc))
    simp only [push_eq, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.zero_add] at he ⊢
    convert he using 1

def write (x : Option (Bits × ℕ)) : Writer := fun acc ↦ do
  let (ys, t) ← x
  return push ys acc t

def seq (f g : Writer) : Writer := fun acc ↦ do
  let (a, t) ← f acc
  let (b, s) ← g a
  return (b, t + s)

def Runs (f : Writer) (xs : Bits) (t : ℕ) :=
  ∀ acc, f acc = some (xs.reverse ++ acc, t)

theorem written {x : Option (Bits × ℕ)} {ys : Bits} {t : ℕ} (h : x = some (ys, t)) :
    Runs (write x) ys (t + (2 * ys.length + 2)) := by
  intro acc
  simp [write, h, push_eq]

theorem sequence {f g : Writer} {xs ys : Bits} {t u : ℕ}
    (hf : Runs f xs t) (hg : Runs g ys u) : Runs (seq f g) (xs ++ ys) (t + u) := by
  intro acc
  simp [seq, hf acc, hg _, List.reverse_append, List.append_assoc]

def collect : (n : ℕ) → (Fin n → Writer) → Writer
  | 0, _ => fun acc ↦ some (acc, 0)
  | n+1, f => seq (f 0) (collect n fun i ↦ f i.succ)

def Refines (x : Option (Bits × ℕ)) (f : Writer) :=
  ∀ {ys t}, x = some (ys, t) → ∃ u, Runs f ys u ∧ Compared t u

theorem collected {n : ℕ} {x : Fin n → Option (Bits × ℕ)} {f : Fin n → Writer}
    (h : ∀ i, Refines (x i) (f i)) :
    Refines (EmitBackMap.collect n x) (collect n f) := by
  induction n with
  | zero =>
    intro ys t he
    cases he
    exact ⟨0, fun _ ↦ rfl, le_rfl, le_rfl⟩
  | succ n ih =>
    intro ys t he
    rw [EmitBackMap.collect] at he
    obtain ⟨⟨a, r⟩, ha, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨b, s⟩, hb, he⟩ := Option.bind_eq_some_iff.mp he
    cases he
    obtain ⟨u, hu, lu, uu⟩ := h 0 ha
    obtain ⟨v, hv, lv, uv⟩ := ih (x := fun i ↦ x i.succ) (f := fun i ↦ f i.succ)
      (fun i ↦ h i.succ) hb
    exact ⟨_, sequence hu hv, by omega, by omega⟩

end FlatnessBits.StackAppend
