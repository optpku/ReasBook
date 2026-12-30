/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_1.ch3_sec3_1_theorem_3_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Levels

/-! Executable rational projection for the extrema in section 9.1.3.
Rows are indexed by a concrete list. Each step keeps the zero rows and
one inequality for each opposing pair, exactly as in Theorem 3.1.
No finite enumeration of real points is involved. -/
namespace FlatnessBits.Projection
open scoped Matrix
variable {m n : ℕ}

structure System (n : ℕ) where
  m : ℕ
  A : Matrix (Fin m) (Fin n) ℚ
  b : Fin m → ℚ

def System.set (s : System n) := rational_matrix_polyhedron s.A s.b

abbrev Index (m : ℕ) := (Fin m × Fin m) ⊕ Fin m

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def rows : List (Index m) :=
  let ids := List.finRange m
  let pos := ids.filter fun i ↦ decide (0 < A i (Fin.last n))
  let neg := ids.filter fun i ↦ decide (A i (Fin.last n) < 0)
  let zero := ids.filter fun i ↦ decide (A i (Fin.last n) = 0)
  (pos ×ˢ neg).map Sum.inl ++ zero.map Sum.inr

theorem pair_mem (i k : Fin m) :
    Sum.inl (i,k) ∈ rows A ↔ 0 < A i (Fin.last n) ∧ A k (Fin.last n) < 0 := by
  simp [rows]

theorem single_mem (i : Fin m) :
    Sum.inr i ∈ rows A ↔ A i (Fin.last n) = 0 := by
  simp [rows]

theorem row_count : (rows A).length ≤ m * m + m := by
  simp only [rows, List.length_append, List.length_map, List.length_product]
  have hf (p : Fin m → Bool) : ((List.finRange m).filter p).length ≤ m := by
    simpa using List.length_filter_le p (List.finRange m)
  exact Nat.add_le_add (Nat.mul_le_mul (hf _) (hf _)) (hf _)

def combine (v : Fin m → ℚ) : Index m → ℚ
  | .inl (i, k) => A i (Fin.last n) * v k - A k (Fin.last n) * v i
  | .inr i => v i

def step : System n :=
  ⟨(rows A).length,
    Matrix.of fun i j ↦ combine A (fun k ↦ A k j.castSucc) ((rows A).get i),
    fun i ↦ combine A b ((rows A).get i)⟩

def holds (x : Fin n → ℝ) (i : Index m) : Prop :=
  (∑ j : Fin n, (combine A (fun k ↦ A k j.castSucc) i : ℝ) * x j) ≤ (combine A b i : ℝ)

theorem step_rows (x : Fin n → ℝ) :
    x ∈ (step A b).set ↔ ∀ i ∈ rows A, holds A b x i := by
  change (∀ i : Fin (rows A).length, holds A b x ((rows A).get i)) ↔ _
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    exact h j
  · exact fun h i ↦ h _ (List.get_mem _ i)

theorem pair_holds (x : Fin n → ℝ) (i k : Fin m) :
    holds A b x (.inl (i,k)) ↔
      (A i (Fin.last n) : ℝ) * (∑ j : Fin n, (A k j.castSucc : ℝ) * x j) -
        (A k (Fin.last n) : ℝ) * (∑ j : Fin n, (A i j.castSucc : ℝ) * x j) ≤
      (A i (Fin.last n) : ℝ) * (b k : ℝ) - (A k (Fin.last n) : ℝ) * (b i : ℝ) := by
  simp only [holds, combine, Rat.cast_sub, Rat.cast_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem step_spec (x : Fin n → ℝ) :
    x ∈ (step A b).set ↔
      ∃ y : ℝ, Fin.snoc x y ∈ rational_matrix_polyhedron A b := by
  rw [step_rows]
  simp only [mem_rational_matrix_polyhedron]
  rw [← fourier_motzkin_step_iff_exists_last_coordinate, satisfies_fourier_motzkin_step_iff]
  simp only [Matrix.map_apply, Rat.coe_castHom, Rat.cast_pos, Rat.cast_lt_zero,
    Rat.cast_eq_zero]
  constructor
  · intro h
    exact ⟨fun i k hi hk ↦ (pair_holds A b x i k).mp
      (h _ ((pair_mem A i k).mpr ⟨hi,hk⟩)), fun i hi ↦ h _ ((single_mem A i).mpr hi)⟩
  · rintro ⟨hp,hz⟩ (⟨i,k⟩|i) hi
    · obtain ⟨hi,hk⟩ := (pair_mem A i k).mp hi
      exact (pair_holds A b x i k).mpr (hp i k hi hk)
    · exact hz i ((single_mem A i).mp hi)

end FlatnessBits.Projection

namespace FlatnessBits.Projection

variable {n : ℕ}

def first : {n : ℕ} → System (n + 1) → System 1
  | 0, s => s
  | _ + 1, s => first (step s.A s.b)

def values (s : System (n + 1)) : Set ℝ := (fun x ↦ x 0) '' s.set

theorem step_values (s : System (n + 2)) :
    values (step s.A s.b) = values s := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := (step_spec s.A s.b x).mp hx
    refine ⟨Fin.snoc x y,hy,?_⟩
    exact Fin.snoc_castSucc (n := n + 1) (α := fun _ ↦ ℝ) y x 0
  · rintro ⟨x,hx,rfl⟩
    refine ⟨Fin.init x,(step_spec _ _ _).mpr ⟨x (Fin.last _),?_⟩,rfl⟩
    rwa [Fin.snoc_init_self]

theorem first_values (s : System (n + 1)) :
    values (first s) = values s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [first,ih,step_values]

def rowBound : ℕ → ℕ → ℕ
  | 0, m => m
  | n + 1, m => rowBound n (m * m + m)

theorem first_size (s : System (n + 1)) {m : ℕ} (h : s.m ≤ m) :
    (first s).m ≤ rowBound n m := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih =>
    rw [first,rowBound]
    exact ih _ ((row_count _).trans (Nat.add_le_add (Nat.mul_le_mul h h) h))

end FlatnessBits.Projection
