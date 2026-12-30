/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpRange

namespace FlatnessBits.SearchRange
open Binary BitRoutine Polynomial
attribute [local irreducible] DimensionRead.choose

def Solves (r : BitRoutine) (n : ℕ) :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    ∃ y, r.Emits (system A b) y ∧ ChildAnswers.Correct A b y

theorem fixed (n : ℕ) : ∃ r, Solves r n := by
  obtain ⟨r,_,hr⟩ := (FixedChapterNine.search n).2
  refine ⟨r,?_⟩
  intro m A b
  obtain ⟨y,t,ht,hc,_⟩ := hr A b
  rw [IndexedCode.compute,IndexedCode.exact_run] at ht
  exact ⟨y,⟨t,ht⟩,hc⟩

theorem bounded (d : ℕ) : ∃ r, ∀ n ≤ d, Solves r n := by
  induction d with
  | zero =>
    obtain ⟨r,hr⟩ := fixed 0
    refine ⟨r,?_⟩
    intro n hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact hr
  | succ d ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := fixed (d+1)
    refine ⟨DimensionRead.choose (d+1) s r,?_⟩
    intro n hn m A b
    rcases Nat.eq_or_lt_of_le hn with eq | lt
    · subst n
      obtain ⟨y,he,hc⟩ := hs A b
      exact ⟨y,DimensionRead.chosen A b (by rw [if_pos rfl]; exact he),hc⟩
    · obtain ⟨y,he,hc⟩ := hr n (Nat.le_of_lt_succ lt) A b
      exact ⟨y,DimensionRead.chosen A b (by rw [if_neg lt.ne]; exact he),hc⟩

/-- The solver and the exact interpreter use the same code and the same deadline. -/
theorem measured (d : ℕ) : ∃ (r : BitRoutine) (p q : Polynomial ℕ),
    (∀ l, p.eval l = r.fuel l) ∧ ∀ n ≤ d, FeasibilityCorrect ⟨r.code,p⟩ n ∧
      ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        ∃ y t, IndexedCode.compute r (system A b) = some (y,t) ∧
          run r.code (system A b) (p.eval (system A b).length) = some (y,t) ∧
          ChildAnswers.Correct A b y ∧ y.length < t ∧
          t ≤ q.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨r,hr⟩ := bounded d
  obtain ⟨p,hp⟩ := r.polynomial
  obtain ⟨q,hq⟩ := SharpRange.bounded_cost d r
  refine ⟨r,p,q,hp,?_⟩
  intro n hn
  constructor
  · intro m A b
    obtain ⟨y,he,hc⟩ := hr n hn A b
    rcases hc with ⟨z,rfl⟩ | ⟨h,rfl⟩
    · exact .inl ⟨z,to_solver p hp he⟩
    · exact .inr ⟨h,to_solver p hp he⟩
  · intro m A b
    obtain ⟨y,he,hc⟩ := hr n hn A b
    obtain ⟨t,ht,hl,hb⟩ := hq hn A b y he
    refine ⟨y,t,ht,?_,hc,hl,hb⟩
    rw [IndexedCode.compute,IndexedCode.exact_run] at ht
    rw [hp]
    exact ht

end FlatnessBits.SearchRange
