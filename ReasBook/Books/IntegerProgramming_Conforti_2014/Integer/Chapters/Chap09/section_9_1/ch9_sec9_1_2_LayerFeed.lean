/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainFrontier

/-! Exercise 9.10. Hand a computed child directly to compact descent.
Only the measured routines contribute to the subtotal. -/
namespace FlatnessBits.LayerFeed
open LiftPath SystemReader PlainTape
variable {α β : Type} {m n : ℕ}

abbrev Job (α : Type) := Option (α × ℕ)

def pay (t : ℕ) (x : Job α) : Job α := x.map fun a ↦ (a.1,t+a.2)

def feed (x : Job α) (f : α → Job β) : Job β :=
  Option.bind x fun a ↦ pay a.2 (f a.1)

def Same (x y : Job α) : Prop :=
  (x = none ∧ y = none) ∨ ∃ a t u, x = some (a,t) ∧ y = some (a,u) ∧ u ≤ 23*t

theorem unchanged (x : Job α) : Same x x := by
  rcases x with _|⟨a,t⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨a,t,t,rfl,rfl,by omega⟩

theorem append {x y : Job α} (h : Same x y) {t u : ℕ} (hu : u ≤ 23 * t) :
    Same (pay t x) (pay u y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨a,i,j,rfl,rfl,hj⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨a,t+i,u+j,rfl,rfl,by omega⟩

theorem bind {x y : Job α} {f g : α → Job β} (h : Same x y)
    (hf : ∀ a, Same (f a) (g a)) : Same (feed x f) (feed y g) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨a,i,j,rfl,rfl,hj⟩
  · exact .inl ⟨rfl,rfl⟩
  exact append (hf a) hj

theorem assoc (x : Job α) (f : α → Job β) {γ : Type} (g : β → Job γ) :
    feed (feed x f) g = feed x (fun a ↦ feed (f a) g) := by
  rcases x with _|⟨a,t⟩
  · rfl
  simp only [feed, Option.bind_some, pay]
  rcases f a with _|⟨b,u⟩
  · rfl
  simp only [Option.map_some, Option.bind_some, Option.map_map, Function.comp_def, Nat.add_assoc]

def image (f : α → β) (x : Job α) : Job β := x.map fun a ↦ (f a.1,a.2)

theorem map_same (f : α → β) {x y : Job α} (h : Same x y) :
    Same (image f x) (image f y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨a,i,j,rfl,rfl,hj⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨f a,i,j,rfl,rfl,hj⟩

def write (s : Input) := finish (header s)

theorem written (s : Input) : (write s).1 = s.encode := (flushed (header_ok s)).output

theorem legal (s : Input) : MarkerHeader.Encoded s.n (write s).1 :=
  ⟨s,written s,le_rfl⟩

def enter (s : Input) : Job (Answer s.n) :=
  pay (write s).2 (DirectDescent.call (m := s.m) CompactDescent.run (write s).1 (legal s))

theorem pay_add (x : Job α) (t u : ℕ) : pay t (pay u x) = pay (t+u) x := by
  simp only [pay, Option.map_map, Function.comp_def, Nat.add_assoc]

theorem reader (s : Input) (f : FixedDescent.Runner s.m s.n)
    (xs : Bits) (h : MarkerHeader.Encoded s.n xs) (e : xs = s.encode) :
    DirectDescent.call f xs h = pay (MarkerHeader.cost s) (f s.A s.b s.encode) := by
  subst xs
  obtain ⟨m,n,A,b⟩ := s
  simp only [Input.encode, DirectDescent.handoff]
  cases f A b (system A b) with
  | none => rfl
  | some y => cases y; rfl

theorem decoded (s : Input) :
    enter s = pay ((write s).2 + MarkerHeader.cost s) (CompactDescent.run s.A s.b s.encode) := by
  unfold enter
  rw [reader s _ _ (legal s) (written s),pay_add]

theorem prior (s : Input) : ∃ t, CompactChild.run s.n s.encode =
    pay t (CompactDescent.run s.A s.b s.encode) := by
  obtain ⟨_,hp⟩ := CanonicalInput.encoded
  obtain ⟨t,ht,_⟩ := hp s
  refine ⟨t,?_⟩
  rw [CompactChild.run,ht]
  simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceDIte]
  cases CompactDescent.run s.A s.b s.encode with
  | none => rfl
  | some y => cases y; rfl

theorem handoff (s : Input) :
    Same (feed (EmitSystem.run s) (CompactChild.run s.n)) (enter s) := by
  obtain ⟨t,ht⟩ := prior s
  have hl := PlainProject.paid s
  have hw : (write s).2 ≤ 8*s.encode.length+3 := (flushed (header_ok s)).bounds.2
  have hr := MarkerLimit.input s
  rw [decoded, PlainProject.emitted, feed]
  simp only [Option.bind_some, ht]
  rw [pay_add]
  exact append (unchanged _) (by omega)

end FlatnessBits.LayerFeed
