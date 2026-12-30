/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_30.Lines

namespace Crucipixel.Search
variable {α β : Type} {m n : ℕ}

/-- A returned witness satisfies the predicate. Failure rules out *all*
witnesses, even ones later in the search order. -/
def Correct (P : α → Prop) : Option α → Prop
  | none => ¬ ∃ x, P x
  | some x => P x

theorem correct_iff {P Q : α → Prop} {r : Option α}
    (e : ∀ x, P x ↔ Q x) : Correct P r ↔ Correct Q r := by
  cases r <;> simp [Correct,e]

def attempt (f : α → Option β) : List α → Option β
  | [] => none
  | a :: t => match f a with
    | none => attempt f t
    | some b => some b

theorem attempt_correct (f : α → Option β) (P : α → β → Prop)
    (h : ∀ a, Correct (P a) (f a)) (l : List α) :
    Correct (fun b => ∃ a ∈ l, P a b) (attempt f l) := by
  induction l with
  | nil => simp [attempt,Correct]
  | cons a l ih =>
    have ha := h a
    rw [attempt]
    cases e : f a with
    | none =>
      rw [e,Correct] at ha
      exact (correct_iff (P := fun b => ∃ a ∈ l, P a b) (by
        intro b
        simp only [List.mem_cons]
        constructor
        · rintro ⟨v,hv,hvb⟩; exact ⟨v,.inr hv,hvb⟩
        · rintro ⟨v,rfl|hv,hvb⟩
          · exact (ha ⟨b,hvb⟩).elim
          exact ⟨_,hv,hvb⟩)).mp ih
    | some b =>
      rw [e,Correct] at ha
      exact ⟨a,List.mem_cons_self,ha⟩

theorem map_correct (f : α → β) {P : α → Prop} {r : Option α} (h : Correct P r) :
    Correct (fun b => ∃ a, P a ∧ f a = b) (r.map f) := by
  cases r with
  | none =>
    rw [Correct] at h
    rintro ⟨b,a,ha,_⟩
    exact h ⟨a,ha⟩
  | some a => exact ⟨a,h,rfl⟩

/-- Try one admissible row, discard the incompatible column suffixes,
and stop a branch as soon as any column has no completion. At a leaf
the supplied test sees the entire board, including all previous rows. -/
def search : {m : ℕ} → Pools m n → Pools n m → (Board m n → Bool) → Option (Board m n)
  | 0, _, cs, ok => if live cs && ok 0 then some 0 else none
  | _+1, rs, cs, ok =>
    if live cs then
      attempt (fun v =>
        (search (later rs) (advance cs v) (fun x => ok (push v x))).map
          (push v)) (rs 0)
    else none

theorem search_correct (rs : Pools m n) (cs : Pools n m) (ok : Board m n → Bool) :
    Correct (fun x => Fits rs cs x ∧ ok x = true) (search rs cs ok) := by
  induction m with
  | zero =>
    rw [search]
    split
    · rename_i h
      obtain ⟨hl,ho⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨⟨fun i => Fin.elim0 i,fun j => ?_⟩,ho⟩
      have hn := (live_iff cs).mp hl j
      cases e : cs j with
      | nil => exact (hn e).elim
      | cons w ws => exact List.mem_cons.mpr (.inl (Subsingleton.elim ..))
    · rename_i h
      rintro ⟨x,hx,hox⟩
      rw [Subsingleton.elim x 0] at hox
      exact h (Bool.and_eq_true_iff.mpr ⟨alive hx,hox⟩)
  | succ m ih =>
    rw [search]
    split
    · let f := fun v : Strip n =>
        (search (later rs) (advance cs v) (fun x => ok (push v x))).map (push v)
      let P := fun (v : Strip n) (b : Board (m+1) n) =>
        ∃ x, (Fits (later rs) (advance cs v) x ∧ ok (push v x) = true) ∧
          push v x = b
      have a := attempt_correct f P (fun v => map_correct (push v)
        (ih (later rs) (advance cs v) (fun x => ok (push v x)))) (rs 0)
      refine (correct_iff ?_).mp a
      intro b
      constructor
      · rintro ⟨v,hv,x,⟨hx,ho⟩,rfl⟩
        exact ⟨(fits_push ..).mpr ⟨hv,hx⟩,ho⟩
      · rintro ⟨hb,ho⟩
        rw [← rebuild b,fits_push] at hb
        exact ⟨_,hb.1,_,⟨hb.2,by rw [rebuild]; exact ho⟩,rebuild b⟩
    · rename_i e
      rintro ⟨x,hx,_⟩
      exact e (alive hx)

end Crucipixel.Search
