/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Levels
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Recovery
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Substitution

/-! Exercise 9.10. The counters below concern the evaluation of a supplied
coordinate decomposition. They count visited nodes, leaf machine steps and
scalar arithmetic for back substitution separately from tree generation.
An upper bound on range length is independent of the encoding size of each
level. Both are needed for the fixed-dimensional polynomial. -/

namespace FlatnessBits.BranchSearch
variable {n m : ℕ}

theorem cost_branches (ts : List (Tree n)) (b : ℕ) (h : ∀ t ∈ ts, budget t ≤ b) :
    budget (branches ts) ≤ ts.length * (b+1) + 1 := by
  induction ts with
  | nil => simp [branches,budget]
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have hs := ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
    change budget (.split t (branches ts)) ≤ _
    rw [budget,List.length_cons, Nat.succ_mul]
    omega

def cap : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => 5 * s + 7
  | n+1, l, k, s => l * (cap n l k (s * (k + 8)) + ops n + 2) + 1

open Polynomial in
noncomputable def costPoly : ℕ → Polynomial ℕ → Polynomial ℕ → Polynomial ℕ → Polynomial ℕ
  | 0, _, _, s => C 5 * s + C 7
  | n+1, l, k, s => l * (costPoly n l k (s * (k + C 8)) + C (ops n) + C 2) + 1

theorem eval_costPoly (n : ℕ) (l k s : Polynomial ℕ) (x : ℕ) :
    (costPoly n l k s).eval x = cap n (l.eval x) (k.eval x) (s.eval x) := by
  induction n generalizing s with
  | zero => simp [costPoly,cap]
  | succ n ih => simp [costPoly,cap,ih]

theorem empty_arity (A : Matrix (Fin m) (Fin 0) ℚ) : A = 0 := by
  ext i j
  exact Fin.elim0 j

end FlatnessBits.BranchSearch

namespace FlatnessBits.BranchSearch
variable {n m : ℕ}

theorem cap_enumerate
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (ranges : Fin n → List ℤ)
    (l k s : ℕ) (hs : rational_linear_system_encoding_size A b ≤ s)
    (hl : ∀ i, (ranges i).length ≤ l)
    (hk : ∀ i, ∀ x ∈ ranges i, EncodingSize.integer x ≤ k) :
    budget (enumerate A b ranges) ≤ cap n l k s := by
  induction n generalizing b s with
  | zero =>
    rw [empty_arity A] at hs
    rw [enumerate,budget,cap]
    omega
  | succ n ih =>
    rw [enumerate,cap]
    refine (cost_branches _ (cap n l k (s * (k + 8)) + ops n + 1) ?_).trans ?_
    rotate_left
    · rw [List.length_map]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl 0)) 1
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      rw [budget]
      apply Nat.add_le_add_right
      apply Nat.add_le_add_right
      exact ih _ _ _ _ ((substitution_size A b x).trans
        (Nat.mul_le_mul hs (Nat.add_le_add_right (hk 0 x hx) 8)))
        (fun i ↦ hl i.succ) (fun i ↦ hk i.succ)

end FlatnessBits.BranchSearch

namespace FlatnessBits.BranchSearch
variable {n m : ℕ}

/-- In fixed dimension the evaluation counters are bounded by a polynomial
whenever the supplied lists have polynomial length and entries of polynomial size.
This does not identify scalar arithmetic with bit-machine steps. -/
theorem bounded_cost (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (ranges : Fin n → List ℤ) (l k : Polynomial ℕ)
    (hl : ∀ i, (ranges i).length ≤ l.eval (rational_linear_system_encoding_size A b))
    (hk : ∀ i, ∀ x ∈ ranges i,
      EncodingSize.integer x ≤ k.eval (rational_linear_system_encoding_size A b)) :
    let r := solve (enumerate A b ranges)
    r.visits + r.bits + r.arith ≤
      (costPoly n l k Polynomial.X).eval (rational_linear_system_encoding_size A b) := by
  dsimp only
  rw [eval_costPoly, Polynomial.eval_X]
  exact (cost_le _).trans (cap_enumerate A b ranges _ _ _ le_rfl hl hk)

end FlatnessBits.BranchSearch

namespace FlatnessBits.BranchSearch
variable {n m : ℕ}

def searchIntervals (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lo hi : Fin n → ℚ) :=
  solve (enumerate A b (fun i ↦ Levels.levels (lo i) (hi i)))

/-- Every integer point of the polyhedron lies in the specified coordinate
intervals. No promise of feasibility or full dimensionality is required. -/
theorem intervals_correct (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lo hi : Fin n → ℚ)
    (h : ∀ x ∈ points A b, ∀ i, lo i ≤ (x i : ℚ) ∧ (x i : ℚ) ≤ hi i) :
    (∀ z, (searchIntervals A b lo hi).answer = some z →
      Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
    ((searchIntervals A b lo hi).answer = none ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  refine bounded_search A b (fun i ↦ Levels.levels (lo i) (hi i)) ?_
  intro hf
  obtain ⟨x,hx⟩ := contains_integral_point_iff.mp hf
  exact ⟨x,hx,fun i ↦ Levels.mem_levels.mpr (h x hx i)⟩

theorem intervals_cost (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lo hi : Fin n → ℚ) (width bits : Polynomial ℕ)
    (hw : ∀ i, (hi i : ℝ) - (lo i : ℝ) ≤
      ((width.eval (rational_linear_system_encoding_size A b) : ℕ) : ℝ))
    (hb : ∀ i, max (EncodingSize.rational (lo i)) (EncodingSize.rational (hi i)) ≤
      bits.eval (rational_linear_system_encoding_size A b)) :
    let r := searchIntervals A b lo hi
    r.visits + r.bits + r.arith ≤
      (costPoly n (width+1) bits Polynomial.X).eval (rational_linear_system_encoding_size A b) := by
  refine bounded_cost A b (fun i ↦ Levels.levels (lo i) (hi i)) (width+1) bits ?_ ?_
  · intro i
    rw [Polynomial.eval_add, Polynomial.eval_one]
    exact_mod_cast Levels.count (hw i) (Nat.cast_nonneg _)
  · intro i x hx
    exact (Levels.size hx).trans (hb i)

end FlatnessBits.BranchSearch
