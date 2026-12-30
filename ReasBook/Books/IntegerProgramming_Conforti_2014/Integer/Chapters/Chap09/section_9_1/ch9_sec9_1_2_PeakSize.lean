/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexBudget

/-! Uniform bounds on coordinate magnitudes and on the number of entries
in the list of feasible intersections, including repetitions. -/

namespace FlatnessBits.PeakSize
open EncodingSize
variable {m n : ℕ}

def peak : List (Fin n → ℚ) → ℕ
  | [] => 0
  | x :: xs => max (rationalVector x) (peak xs)

theorem mem (xs : List (Fin n → ℚ)) (x : Fin n → ℚ) (hx : x ∈ xs) :
    rationalVector x ≤ peak xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [peak]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem polynomial : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    peak (VertexList.points A b) ≤ p.eval (VertexBudget.size A b) := by
  obtain ⟨p,hp⟩ := VertexLength.polynomial
  refine ⟨p,?_⟩
  intro m n A b
  have aux (xs : List (Fin n → ℚ)) (h : ∀ y ∈ xs, y ∈ VertexList.points A b) :
      peak xs ≤ p.eval (VertexBudget.size A b) := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (h y List.mem_cons_self)
      have hu := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2).1
      rw [peak]
      exact max_le (hp A b r (isUnit_iff_ne_zero.mpr hu))
        (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
  exact aux _ (fun _ h ↦ h)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem coordinates (y : Fin n → ℚ) (hy : y ∈ VertexList.points A b) (j : Fin n) :
    |y j| ≤ (2 : ℚ) ^ peak (VertexList.points A b) := by
  have hj : EncodingSize.rational (y j) ≤ rationalVector y :=
    Finset.single_le_sum (f := fun i ↦ EncodingSize.rational (y i)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  have he := hj.trans (mem _ y hy)
  rw [rational_eq] at he
  have hn : (y j).num.natAbs < 2 ^ peak (VertexList.points A b) :=
    Nat.size_le.mp (by omega)
  have hd : (1 : ℚ) ≤ (y j).den := by exact_mod_cast (y j).den_pos
  calc
    |y j| = |((y j).num : ℚ) / (y j).den| := by rw [Rat.num_div_den]
    _ = |((y j).num : ℚ)| / (y j).den := by
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
    _ ≤ |((y j).num : ℚ)| := div_le_self (abs_nonneg _) hd
    _ = ((y j).num.natAbs : ℚ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ ≤ _ := by exact_mod_cast hn.le

theorem count : ((VertexList.points A b).length : ℚ) ≤ (2 : ℚ) ^ (m*n) := by
  have h : (VertexList.points A b).length ≤ (2 : ℕ) ^ (m*n) := by
    rw [VertexList.points, List.length_map, pow_mul]
    apply (List.length_filter_le _ _).trans
    rw [VertexTest.tuples_length]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  exact_mod_cast h

end FlatnessBits.PeakSize
