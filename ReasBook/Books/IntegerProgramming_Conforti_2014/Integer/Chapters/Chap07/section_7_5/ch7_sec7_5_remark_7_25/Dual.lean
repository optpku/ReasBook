/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_remark_7_25.Geometry

/-! A bounded section of the cone of valid rows. Its generators provide
a short matrix description, independently of how many points and rays are given. -/
namespace Remark725
open EncodingSize EllipsoidCut EllipsoidCut.Grid EllipsoidCut.Grid.Truncate
open EllipsoidCut.Grid.Homogeneous
open FixedQuery (realVec)
open scoped Matrix

variable {n k t m : ℕ} {v : Fin k → Vec n} {r : Fin t → Vec n}

def tests (v : Fin k → Vec n) (r : Fin t → Vec n) :
    Matrix (Fin (k+t)) (Fin (n+1)) ℚ :=
  Matrix.of (Fin.append (fun i => lift (v i)) (fun j => Fin.cons 0 (r j)))

lemma tests_iff (v : Fin k → Vec n) (r : Fin t → Vec n) (u : V (n+1)) :
    u ∈ rational_matrix_polyhedron (tests v r) 0 ↔ Valid v r (rest u) (-u 0) := by
  rw [mem_rational_matrix_polyhedron]
  change (∀ i, realVec (tests v r i) ⬝ᵥ u ≤ ((0:ℚ):ℝ)) ↔ _
  have left (i : Fin k) : realVec (tests v r (i.castAdd t)) ⬝ᵥ u ≤ ((0:ℚ):ℝ) ↔
      rest u ⬝ᵥ realVec (v i) ≤ -u 0 := by
    rw [show tests v r (i.castAdd t) = lift (v i) by ext; simp [tests],pair,Rat.cast_zero]
    constructor <;> intro h <;> linarith
  have right (j : Fin t) : realVec (tests v r (j.natAdd k)) ⬝ᵥ u ≤ ((0:ℚ):ℝ) ↔
      rest u ⬝ᵥ realVec (r j) ≤ 0 := by
    rw [show tests v r (j.natAdd k) = Fin.cons 0 (r j) by ext; simp [tests],
      dotProduct_comm (rest u)]
    simp [realVec,rest,dotProduct,Fin.sum_univ_succ]
  exact ⟨fun h => ⟨fun i => (left i).mp (h _),fun j => (right j).mp (h _)⟩,
    fun h i => Fin.addCases (fun l => (left l).mpr (h.1 l)) (fun j => (right j).mpr (h.2 j)) i⟩

def sectionRows (v : Fin k → Vec n) (r : Fin t → Vec n) :=
  region (rational_matrix_polyhedron (tests v r) 0) 0

/-- Scale an arbitrary real row into the bounded section. This works even
for the contradiction row with zero normal. -/
lemma normalize_row {a : V n} {b : ℝ} (h : Valid v r a b) :
    ∃ u ∈ sectionRows v r, ∃ s : ℝ, 0 < s ∧ rest u = s • a ∧ -u 0 = s*b := by
  let z : V (n+1) := Fin.cons (-b) a
  let s := (1+‖z‖)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hr : rest (s • z) = s • a := by ext; simp [rest,z]
  have hb : -(s • z) 0 = s*b := by simp [z]
  refine ⟨s • z,⟨(tests_iff _ _ _).mpr ?_,fun j => ?_⟩,s,hs,hr,hb⟩
  · rw [hr,hb]
    constructor
    · intro i
      rw [smul_dotProduct,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h.1 i) hs.le
    · intro j
      rw [smul_dotProduct,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (h.2 j)
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs,← Real.norm_eq_abs,pow_one]
    unfold s
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [norm_le_pi_norm z j,_root_.norm_nonneg z]

lemma row_pair (x : V n) (u : V (n+1)) :
    (Fin.cons (1:ℝ) x : V (n+1)) ⬝ᵥ u ≤ 0 ↔ rest u ⬝ᵥ x ≤ -u 0 := by
  rw [dotProduct_comm (rest u)]
  simp only [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,one_mul,rest]
  constructor <;> intro h <;> linarith

lemma rows_exact {w : Fin m → Vec (n+1)}
    (e : sectionRows v r = convexHull ℝ (Set.range fun i => realVec (w i))) :
    hull v r = rational_matrix_polyhedron (Matrix.of fun i => tail (w i))
      (fun i => -w i 0) := by
  ext x
  rw [mem_rational_matrix_polyhedron]
  change _ ↔ ∀ i, rest (realVec (w i)) ⬝ᵥ x ≤ ((-w i 0:ℚ):ℝ)
  simp only [Rat.cast_neg]
  constructor
  · intro hx i
    have hi : realVec (w i) ∈ sectionRows v r := by
      rw [e]
      exact subset_convexHull ℝ _ ⟨i,rfl⟩
    exact member_valid ((tests_iff _ _ _).mp hi.1) hx
  · intro hx
    refine of_all_valid fun a b h => ?_
    obtain ⟨u,hu,s,hs,hr,hb⟩ := normalize_row h
    rw [e] at hu
    have hi := (row_pair x u).mp (convex_valid (fun i => (row_pair x (realVec (w i))).mpr
      (hx i)) hu)
    rwa [hr,hb,smul_dotProduct,smul_eq_mul,mul_le_mul_iff_right₀ hs] at hi

end Remark725
