/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_30.Play

/-! A position-independent consistency check on the printed clues.
It does not assign any of the extracted tokens to a row or column. -/
namespace Crucipixel.Search
variable {m n : ℕ}

def black (z : ℤ) : ℕ := if z = 1 then 1 else 0

theorem runs_sum (k : ℕ) (v : List ℤ) :
    (runs k v).sum = k + (v.map black).sum := by
  induction v generalizing k with
  | nil => cases k <;> simp [runs]
  | cons z v ih =>
    by_cases h : z = 1
    · simp [runs,h,black,ih]; omega
    by_cases e : k = 0 <;> simp [runs,h,e,black,ih]

theorem line_sum (v : Strip n) : (line v).sum = ∑ j, black (v j) := by
  simp [line,runs_sum,List.map_ofFn,List.sum_ofFn,Function.comp_def]

def count (x : Grid m n) := ∑ i, ∑ j, black (x (i,j))

theorem totals {R : Fin m → List ℕ} {C : Fin n → List ℕ} {x}
    (hx : model R C x) :
    (∑ i, (R i).sum) = count x ∧ (∑ j, (C j).sum) = count x := by
  have h := (exercise_2_30 ..).mp hx
  constructor
  · simp_rw [← h.2.1,line_sum]; rfl
  · simp_rw [← h.2.2,line_sum]
    exact Finset.sum_comm

def mass (r : Clues) := (r.map List.sum).sum

lemma mass_eq (r : Clues) : mass r = ∑ i, (r.get i).sum := by
  unfold mass
  conv_lhs => rw [← List.ofFn_get r,List.map_ofFn]
  exact List.sum_ofFn

/-- If the combined multiset of runs is known, the number of black
cells is determined without assuming any layout or even a split point. -/
theorem twice {r c : Clues} {x} (hx : model r.get c.get x)
    {tokens : List ℕ} (faithful : tokens.Perm (r.flatten ++ c.flatten)) :
    tokens.sum = 2 * count x := by
  obtain ⟨hr,hc⟩ := totals hx
  rw [faithful.sum_eq,List.sum_append,List.sum_flatten,List.sum_flatten]
  change mass r + mass c = _
  rw [mass_eq,mass_eq,hr,hc,two_mul]

/-- Page 95, in *extraction* order only. No row or column metadata. -/
def tokens95 : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 2, 3, 1, 3, 1, 1, 1, 3, 3, 4, 1, 1, 2, 1, 2, 6, 2, 4, 1, 2, 3, 1, 1, 3, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 3, 1, 4, 2, 2, 2]

theorem page95_count {r c : Clues} {x} (hx : model r.get c.get x)
    (faithful : tokens95.Perm (r.flatten ++ c.flatten)) : count x = 52 := by
  have e := twice hx faithful
  have num : tokens95.sum = 104 := by decide
  omega

end Crucipixel.Search
