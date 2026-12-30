/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_proposition_2_29
import Mathlib

/-! Exercise 2.28. The zero-dimensional cube consists of the unique
empty vector. Zero rows suffice there. Keep natural subtraction separate
from the signed exponent in the printed positive-dimensional bound. -/
namespace Parity228
open Matrix Finset
variable {m n : ℕ}

def Exact (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :=
  pure_integer_points (polyhedron_le_set A b) =
    {x ∈ zero_one_cube n | Even ((univ.filter fun i : Fin n => x i = 1).card)}

lemma origin (x : Fin 0 → ℝ) :
    x ∈ zero_one_cube 0 ∧ Even ((univ.filter fun i : Fin 0 => x i = 1).card) := by
  refine ⟨mem_zero_one_cube_iff.mpr (fun i => Fin.elim0 i),?_⟩
  simp

theorem dimension_zero (A : Matrix (Fin m) (Fin 0) ℝ) (b : Fin m → ℝ) :
    Exact A b ↔ ∀ i, 0 ≤ b i := by
  constructor
  · intro he i
    have h : (0 : Fin 0 → ℝ) ∈ pure_integer_points (polyhedron_le_set A b) := by
      rw [he]; exact origin _
    have e := (mem_polyhedron_le_set_iff.mp (mem_pure_integer_points_iff.mp h).1) i
    simpa using e
  · intro hb
    ext x
    exact iff_of_true
      (mem_pure_integer_points_iff.mpr
        ⟨mem_polyhedron_le_set_iff.mpr (fun i => by simpa [mulVec,dotProduct] using hb i),
          mem_integerVectors_iff.mpr ⟨0,Subsingleton.elim ..⟩⟩) (origin _)

theorem no_rows (A : Matrix (Fin 0) (Fin n) ℝ) (b : Fin 0 → ℝ) :
    Exact A b ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have e := positive (Nat.pos_of_ne_zero hn) A b h
    exact (show 0 < (2:ℕ)^(n-1) by positivity).not_ge e
  · rintro rfl; exact (dimension_zero ..).mpr fun i => Fin.elim0 i

theorem signed (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (h : Exact A b) : (2 : ℝ)^((n : ℤ)-1) ≤ (m : ℝ) := by
  rw [← Int.ofNat_one,← Int.ofNat_sub hn,zpow_natCast]
  exact_mod_cast positive hn A b h

theorem zero_counterexample :
    Exact (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 ∧
    ¬ ((2:ℕ)^((0:ℕ)-1) ≤ 0) ∧
    (2:ℝ)^((0:ℤ)-1) = 1/2 ∧ ¬ ((2:ℝ)^((0:ℤ)-1) ≤ 0) := by
  refine ⟨(dimension_zero ..).mpr (fun i => Fin.elim0 i),?_⟩
  norm_num

/-- Number of odd cube corners: zero at dimension zero and 2^(n-1)
in every positive dimension. Division here is natural-number division. -/
theorem all_dimensions (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (h : Exact A b) :
    (2:ℕ)^n / 2 ≤ m := by
  cases n with
  | zero => simp
  | succ k =>
    have e : (2:ℕ)^k ≤ m := positive (Nat.succ_pos k) A b h
    rw [pow_succ]
    omega

end Parity228
