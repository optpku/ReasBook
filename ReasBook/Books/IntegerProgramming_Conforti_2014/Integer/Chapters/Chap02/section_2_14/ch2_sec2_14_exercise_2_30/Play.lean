/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_30.ILP

namespace Crucipixel.Search
open ExclusionIP
variable {m n : ℕ}

abbrev Picture := List (List ℤ)
abbrev Clues := List (List ℕ)

/-- Only used with a round-trip check, so missing or extra cells
cannot be silently accepted. -/
def load (m n : ℕ) (a : Picture) : Grid m n :=
  fun ij => (((a[ij.1.val]?).bind fun r => r[ij.2.val]?).getD 0)

theorem load_read (x : Grid m n) : load m n (read x) = x := by
  funext ⟨i,j⟩
  simp [load,read_cell]

def verify (r c : Clues) (a : Picture) :=
  let x := load r.length c.length a
  (read x == a) && unique r.get c.get x

theorem verify_iff (r c : Clues) (a : Picture) :
    verify r c a = true ↔ ∃ x, read x = a ∧ solution r.get c.get x ∧
      ∀ y, solution r.get c.get y → y = x := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,unique_iff]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨x,rfl,hx,h⟩
    rw [load_read]
    exact ⟨rfl,hx,h⟩

inductive Report where
  | impossible
  | single (a : Picture)
  | multiple (a b : Picture)
  deriving Repr, DecidableEq

/-- The first search solves the original ILP. If feasible, a second
search solves it with the single extra exclusion row. -/
def play (r c : Clues) : Report :=
  match solve r.get c.get with
  | none => .impossible
  | some x =>
    match other r.get c.get x with
    | none => .single (read x)
    | some y => .multiple (read x) (read y)

/-- The semantic contract includes feasibility of each returned picture,
not just the number of witnesses. -/
def Describes (r c : Clues) : Report → Prop
  | .impossible => ¬ ∃ x, model r.get c.get x
  | .single a => ∃ x, read x = a ∧ model r.get c.get x ∧
      ¬ ∃ y, model r.get c.get y ∧ cut x y
  | .multiple a b => a ≠ b ∧ ∃ x y, read x = a ∧ read y = b ∧
      model r.get c.get x ∧ model r.get c.get y ∧ cut x y

theorem play_correct (r c : Clues) : Describes r c (play r c) := by
  unfold play
  split
  · rename_i e
    exact (solve_none ..).mp e
  · rename_i x e
    have hx := (solve_some _ _ e).1
    split
    · rename_i h
      exact ⟨x,rfl,hx,(other_none ..).mp h⟩
    · rename_i y h
      have hy := other_correct r.get c.get x
      rw [h,Correct] at hy
      exact ⟨fun eq => (cut_iff hy.1.1 hx.1).mp hy.2 ((read_inj.mp eq).symm),
        x,y,rfl,rfl,hx,hy⟩

theorem impossible_iff (r c : Clues) :
    play r c = .impossible ↔ ¬ ∃ x, solution r.get c.get x := by
  simp only [← exercise_2_30]
  constructor
  · intro h
    have spec := play_correct r c
    rw [h] at spec
    exact spec
  · intro no
    simp [play,(solve_none ..).mpr no]

theorem single_iff (r c : Clues) (a : Picture) :
    play r c = .single a ↔ verify r c a = true := by
  rw [verify_iff]
  constructor
  · intro h
    have spec := play_correct r c
    rw [h,Describes] at spec
    obtain ⟨x,e,hx,no⟩ := spec
    have sol := (exercise_2_30 ..).mp hx
    exact ⟨_,e,sol,(exercise_2_30_unique _ _ sol).mpr no⟩
  · rintro ⟨x,rfl,hx,un⟩
    have no := (exercise_2_30_unique _ _ hx).mp un
    unfold play
    cases e : solve r.get c.get with
    | none => exact ((solve_none ..).mp e ⟨x,(exercise_2_30 ..).mpr hx⟩).elim
    | some y =>
      have eq := un y (solve_some _ _ e).2
      subst y
      simp [(other_none ..).mpr no]

theorem multiple_iff (r c : Clues) :
    (∃ a b, play r c = .multiple a b) ↔
    ∃ x y, solution r.get c.get x ∧ solution r.get c.get y ∧ x ≠ y := by
  constructor
  · rintro ⟨a,b,e⟩
    have spec := play_correct r c
    rw [e,Describes] at spec
    obtain ⟨ne,x,y,rfl,rfl,hx,hy,_⟩ := spec
    exact ⟨x,y,(exercise_2_30 ..).mp hx,(exercise_2_30 ..).mp hy,
      fun h => ne (congrArg read h)⟩
  · rintro ⟨x,y,hx,hy,ne⟩
    cases e : play r c with
    | impossible => exact ((impossible_iff ..).mp e ⟨_,hx⟩).elim
    | single a =>
      obtain ⟨z,_,_,un⟩ := (verify_iff ..).mp ((single_iff ..).mp e)
      exact (ne ((un x hx).trans (un y hy).symm)).elim
    | multiple a b => exact ⟨_,_,rfl⟩

end Crucipixel.Search
