/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundingSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DomainTest

/-! Short-circuiting rational witness search. Each inspected candidate
increments the comparison count. The count does not include the arithmetic
within a check or the cost of generating the grid. -/
namespace FlatnessBits.RoundingLoop
open RationalGrid RoundingSearch FlatnessGeometry

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def scan : List (Data n) → Option (Data n) × ℕ
  | [] => (none, 0)
  | p :: ps =>
    if accept A b p then (some p, 1) else
      let ans := scan ps
      (ans.1, ans.2 + 1)

theorem scan_spec (xs : List (Data n)) :
    (scan A b xs).1 = xs.find? (accept A b) ∧
    (scan A b xs).2 ≤ xs.length ∧
    ((scan A b xs).1 = none → (scan A b xs).2 = xs.length) ∧
    ((scan A b xs).1 ≠ none → 0 < (scan A b xs).2) := by
  induction xs with
  | nil => simp [scan]
  | cons p ps ih =>
    obtain ⟨e,h,hn,_⟩ := ih
    cases ha : accept A b p with
    | false => simpa [scan, ha, ← e, h] using hn
    | true => simp [scan, ha]

theorem failed {j : ℕ} (h : trial A b j = none) :
    scan A b (grid n j) = (none, ((2*j+1)*j)^(n*n+n)) := by
  obtain ⟨e,_,hn,_⟩ := scan_spec A b (grid n j)
  have he := e.trans h
  exact Prod.ext he ((hn he).trans (grid_length n j))

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))

theorem advance {k : ℕ} (h : k ≤ level A b hi hk)
    (hf : (scan A b (grid n k)).1 = none) : k+1 ≤ level A b hi hk := by
  apply Nat.lt_of_le_of_ne h
  rintro rfl
  have e := (scan_spec A b (grid n (level A b hi hk))).1.trans (first A b hi hk).1
  rw [hf] at e
  contradiction

/-- The proof of the stopping level is used only to justify recursion.
The first successful scan returns its witness without rerunning that level. -/
def loop (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))
    (k : ℕ) (h : k ≤ level A b hi hk) : Data n × ℕ :=
  match he : scan A b (grid n k) with
  | (some p,t) => (p,t)
  | (none,t) =>
    let z := loop hi hk (k+1) (advance A b hi hk h (by rw [he]))
    (z.1,t+z.2)
termination_by level A b hi hk - k
decreasing_by
  have := advance A b hi hk h (by rw [he])
  omega

theorem loop_spec (k : ℕ) (h : k ≤ level A b hi hk) :
    (loop A b hi hk k h).1 = generate A b hi hk ∧
    (loop A b hi hk k h).2 =
      (∑ j ∈ Finset.Ico k (level A b hi hk), ((2*j+1)*j)^(n*n+n)) +
        (scan A b (grid n (level A b hi hk))).2 := by
  rw [loop]
  by_cases he : k = level A b hi hk
  · subst k
    have e := (scan_spec A b (grid n (level A b hi hk))).1.trans (first A b hi hk).1
    split
    · rename_i p t ht
      rw [ht] at e
      simp [ht, Option.some.inj e]
    · rename_i t ht
      rw [ht] at e
      contradiction
  · have hl := Nat.lt_of_le_of_ne h he
    have hf := failed A b ((first A b hi hk).2 k hl)
    split
    · rename_i p t ht
      simp [ht] at hf
    · rename_i t ht
      rw [ht] at hf
      obtain ⟨e,et⟩ := loop_spec (k+1) hl
      have hcount := (Prod.mk.inj hf).2
      simp only [e,et,hcount,Finset.sum_eq_sum_Ico_succ_bot hl,add_assoc,and_self]
termination_by level A b hi hk - k

def run : Option (Data n × ℕ) :=
  if h : DomainTest.check A b then
    let hd := (DomainTest.check_iff A b).mp h
    some (loop A b hd.1 hd.2 0 (Nat.zero_le _))
  else none

theorem run_iff : (run A b).isSome = true ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
    IsCompact (rational_matrix_polyhedron A b) := by
  rw [← DomainTest.check_iff, run]
  split <;> simp_all

theorem run_sound {p : Data n} {t : ℕ} (h : run A b = some (p, t)) :
    IsUnit p.1.det ∧ E (innerMatrix p.1) p.2 ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E p.1 p.2 := by
  unfold run at h
  split at h
  · rename_i hc
    have hd := (DomainTest.check_iff A b).mp hc
    have e := (loop_spec A b hd.1 hd.2 0 (Nat.zero_le _)).1
    rw [Option.some.inj h] at e
    change p = _ at e
    rw [e]
    exact correct A b hd.1 hd.2
  · contradiction

end FlatnessBits.RoundingLoop
