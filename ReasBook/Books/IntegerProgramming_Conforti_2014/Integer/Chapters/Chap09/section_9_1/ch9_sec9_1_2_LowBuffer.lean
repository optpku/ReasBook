/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowPacket

/-! Accumulate on the right stack. A field never scans the old stack.
The transition theorem includes the empty-input check and the halt. -/
namespace FlatnessBits.LowBuffer
open Binary ProgramChain
open QueueFields (Output)

def code : Program :=
  [.pop false 3 1 2, .push true false 0, .push true true 0, .halt,
   .pop false 7 5 6, .push true true 8, .push true true 9, .push true false 3,
   .push true false 4, .push true true 4]

def framePush : Bits → Bits → ℕ → Output
  | [], acc, c => (false::acc, c+3)
  | b::xs, acc, c => framePush xs (b::true::acc) (c+3)

theorem framed (xs acc : Bits) (c : ℕ) :
    framePush xs acc c = ((frame xs).reverse ++ acc, c + (3*xs.length+3)) := by
  induction xs generalizing acc c with
  | nil => rfl
  | cons b xs ih =>
    rw [framePush, ih, frame, List.reverse_cons, List.reverse_cons, List.length_cons]
    simp only [List.append_assoc, List.singleton_append]
    congr 1
    omega

/-- Return the actual configuration, retaining the right stack. -/
def walk : ℕ → Config → Option Config
  | 0, s => some s
  | t+1, s => do
    let i ← code[s.pc]?
    let u ← advance s i
    walk t u

theorem done {t : ℕ} {s : Config} {r : Bits} (h : walk t s = some ⟨3, [], r, []⟩) :
    execute code (t+1) s = some ([], t+1) := by
  induction t generalizing s with
  | zero => cases h;rfl
  | succ t ih =>
    rw [walk] at h
    obtain ⟨i, hi, hu⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, he, hw⟩ := Option.bind_eq_some_iff.mp hu
    rw [execute, hi]
    simp only [Option.bind_eq_bind, Option.bind_some, he, ih hw]
    rfl

theorem copy_steps (xs acc : Bits) :
    walk (2*xs.length+1) ⟨0, xs, acc, []⟩ = some ⟨3, [], xs.reverse ++ acc, []⟩ := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons, show 2*(xs.length+1)+1 = 2*xs.length+1+2 by omega,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    cases b <;> exact ih _

theorem frame_steps (xs acc : Bits) :
    walk (3*xs.length+2) ⟨4, xs, acc, []⟩ = some ⟨3, [], (frame xs).reverse ++ acc, []⟩ := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons, show 3*(xs.length+1)+2 = 3*xs.length+2+3 by omega]
    simp only [frame, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases b <;> exact ih _

abbrev Writer := Output → Output
def put (xs : Bits) : Writer := fun s ↦ StackAppend.push xs s.1 s.2
def enclose (xs : Bits) : Writer := fun s ↦ framePush xs s.1 s.2

theorem ran (tag : Bool) (xs acc : Bits) :
    let y := (if tag then enclose else put) xs (acc, 0)
    let s : Config := ⟨if tag then 4 else 0, xs, acc, []⟩
    walk (y.2-1) s = some ⟨3, [], y.1, []⟩ ∧ execute code y.2 s = some ([], y.2) := by
  cases tag
  · simp only [Bool.false_eq_true, ↓reduceIte, put, StackAppend.push_eq, Nat.zero_add]
    exact ⟨copy_steps _ _, done (copy_steps _ _)⟩
  · simp only [↓reduceIte, enclose, framed, Nat.zero_add]
    exact ⟨frame_steps _ _, done (frame_steps _ _)⟩

def Writes (w : Writer) (bs : Bits) : Prop :=
  ∃ t, (∀ s, w s = (bs.reverse ++ s.1, s.2+t)) ∧ bs.length ≤ t ∧ t ≤ 4*bs.length

theorem identity : Writes id [] := ⟨0, fun _ ↦ rfl, le_rfl, le_rfl⟩

theorem literal (xs : Bits) (h : xs ≠ []) : Writes (put xs) xs := by
  refine ⟨_, fun s ↦ StackAppend.push_eq xs s.1 s.2, by omega, ?_⟩
  have := List.length_pos_of_ne_nil h
  omega

theorem block (xs : Bits) : Writes (enclose xs) (frame xs) := by
  refine ⟨_, fun s ↦ framed xs s.1 s.2, ?_, ?_⟩ <;> rw [SystemFrames.frame_length] <;> omega

theorem seq {f g : Writer} {xs ys : Bits} (a : Writes f xs) (b : Writes g ys) :
    Writes (g ∘ f) (xs ++ ys) := by
  obtain ⟨t, ht, h₁, h₂⟩ := a
  obtain ⟨u, hu, h₃, h₄⟩ := b
  refine ⟨t+u, fun s ↦ ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, ht, hu, List.reverse_append, List.append_assoc, Nat.add_assoc]
  all_goals rw [List.length_append];omega

def each {α : Type} (f : α → Writer) : {n : ℕ} → (Fin n → α) → Writer
  | 0, _ => id
  | _+1, x => each f (fun i ↦ x i.succ) ∘ f (x 0)

theorem traverse {α : Type} {f : α → Writer} {g : α → Bits}
    (h : ∀ x, Writes (f x) (g x)) {n : ℕ} (v : Fin n → α) :
    Writes (each f v) ((List.ofFn v).flatMap g) := by
  induction n with
  | zero => simpa [each] using identity
  | succ n ih =>
    rw [each, List.ofFn_succ, List.flatMap_cons]
    exact seq (h _) (ih _)

end FlatnessBits.LowBuffer
