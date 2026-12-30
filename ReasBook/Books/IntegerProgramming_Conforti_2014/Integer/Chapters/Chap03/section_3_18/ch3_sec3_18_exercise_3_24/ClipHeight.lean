/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.EndToEnd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Constants.Bounds

/-! For a dense LP the clipping radius is known from Theorem 7.22.
Keep the common denominator of the input and double it once for all
box rows. This also works for the systems with an objective threshold. -/
namespace LPCalls.Dense.Fixed
open EncodingSize EllipsoidCut EllipsoidCut.Grid Explicit722.Constants
open scoped Matrix
variable {n m L H d : ℕ}

lemma enlarge {q : ℚ} (h : Scaled d L q) : Scaled d (L+H) q := by
  obtain ⟨z,e,hz⟩ := h
  exact ⟨z,e,hz.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))⟩

lemma box_integral {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (h : Integral d L A b) (hd : d ≤ 2^L) (H : ℕ) :
    Integral (2*d) (L+1+H) (Truncate.matrix A) (Truncate.right H b) := by
  have half : Scaled (2*d) (L+1) (1/2) :=
    ⟨d,by push_cast; ring,by simp only [Int.natAbs_natCast,pow_succ]; omega⟩
  constructor
  · intro i j
    apply enlarge
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Truncate.matrix,Matrix.of_apply,Fin.append_left]
      refine Fin.addCases (fun r => ?_) (fun r => ?_) k
      · rw [Homogeneous.signs,Fin.append_left,Pi.single_apply]
        split <;> [exact half; exact zero _ _]
      · rw [Homogeneous.signs,Fin.append_right,Pi.single_apply]
        split <;> [exact half.neg; exact zero _ _]
    · simp only [Truncate.matrix,Matrix.of_apply,Fin.append_right]
      exact (h.1 k j).double
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Truncate.right,Fin.append_left]
      refine ⟨((2*d)*2^H : ℕ),by push_cast; rfl,?_⟩
      rw [Int.natAbs_natCast,pow_add,pow_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [Truncate.right,Fin.append_right]
      exact enlarge (h.2 j).double

lemma quartic (hn : n+L ≤ d) (hh : H ≤ (d+1)^2) :
    n*(2*(n*(n-1+(L+1+H)))+3) ≤ major 1 4 d := by
  calc
    _ ≤ d*(2*(d*(d+1+(d+1)^2))+3) := by
      have : n-1+(L+1+H) ≤ d+1+(d+1)^2 := by omega
      gcongr <;> omega
    _ ≤ major 1 4 d := by
      unfold major
      nlinarith [Nat.zero_le (d^3),Nat.zero_le (d^2)]

/-- A proof-only presentation. Neither the augmented rows nor their
vertices have to be computed by the query program. -/
def Small (P : Set (V n)) (u : ℕ) :=
  ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ, ∃ H : ℕ,
    P = Truncate.region (rational_matrix_polyhedron A b) H ∧
    n+length A b ≤ u ∧ H ≤ (u+1)^2

lemma Small.dim {P : Set (V n)} (h : Small P L) : n ≤ L := by
  obtain ⟨_,_,_,_,_,hd,_⟩ := h
  exact (Nat.le_add_right ..).trans hd

lemma Small.hull {P : Set (V n)} (h : Small P L) {W : ℕ} (hw : major 1 4 L ≤ W) :
    Reduce.Hull P W := by
  obtain ⟨m,A,b,H,rfl,hn,hh⟩ := h
  obtain ⟨d,hd,hle,hint⟩ := clear_system A b
  have hb := Truncate.bounded (rational_matrix_polyhedron A b) H
  rw [Truncate.region_eq] at hb ⊢
  suffices ∀ x ∈ (rational_matrix_polyhedron (Truncate.matrix A)
      (Truncate.right H b)).extremePoints ℝ, ∃ v : Vec n,
      x = FixedQuery.realVec v ∧ rationalVector v ≤ W by
    obtain ⟨k,v,e,hv,_⟩ := vertex_list (convex_polyhedron_le_set_local _ _)
      (compact_matrix _ _ hb) this
    exact ⟨k,v,e,hv⟩
  intro x hx
  obtain ⟨_,v,e,hv⟩ := vertex (box_integral hint hle H) (by positivity) hx
  exact ⟨v,e,(vec_le (fun j => (hv j).1)).trans ((quartic hn hh).trans hw)⟩

lemma add_length (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Vec n) (t : ℚ) :
    length (Matrix.of (Fin.cons (-c) A)) (Fin.cons (-t) b) =
      length A b + rationalVector c + rational t := by
  unfold length UniformEllipsoidAlgorithm.rational_linear_system_encoding_size
    UniformEllipsoidAlgorithm.rational_matrix_encoding_size
  rw [Fin.sum_univ_succ,rationalVector_eq_sum (Fin.cons (-t) b),Fin.sum_univ_succ]
  have hrow (i : Fin (m+1)) : Matrix.of (Fin.cons (-c) A) i =
      Fin.cons (α:=fun _ => Vec n) (-c) (fun j => A j) i := rfl
  simp only [hrow,Fin.cons_zero,Fin.cons_succ,Objective.negVec,Cell.neg_size]
  rw [← rationalVector_eq_sum]
  omega

lemma Small.above {P : Set (V n)} (h : Small P L) (c : Vec n) (t : ℚ) :
    Small (Objective.above P c t) (L+rationalVector c+rational t) := by
  obtain ⟨m,A,b,H,rfl,hn,hh⟩ := h
  refine ⟨m+1,Matrix.of (Fin.cons (-c) A),Fin.cons (-t) b,H,?_,?_,?_⟩
  · rw [← Objective.description A b c t]
    ext x
    simp only [Truncate.region,Objective.above,Set.mem_setOf_eq]
    tauto
  · rw [add_length]
    omega
  · exact hh.trans (Nat.pow_le_pow_left (by omega) _)

end LPCalls.Dense.Fixed
