/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.TruncatedBox

/-! Homogenization as in the point/ray representation theorem. Positive
height generators give points, height zero generators give recession directions. -/
namespace EllipsoidCut.Grid.Truncate
open EncodingSize FixedQuery Homogeneous
open scoped Matrix
variable {n m : ℕ}

def homogenize (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Matrix (Fin (m+1)) (Fin (n+1)) ℚ :=
  Matrix.of (Fin.cons (Slack.low n) (fun i => Fin.cons (-b i) (A i)))

def sectionBody (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  region (rational_matrix_polyhedron (homogenize A b) 0) 0

lemma section_mem (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (y : V (n+1)) :
    y ∈ sectionBody A b ↔
      (0 ≤ y 0 ∧ ∀ i, realVec (A i) ⬝ᵥ rest y ≤ y 0*(b i:ℝ)) ∧ ∀ j, |y j| ≤ 2 := by
  simp only [sectionBody,region,Set.mem_setOf_eq,mem_rational_matrix_polyhedron,
    Nat.zero_add,pow_one]
  apply and_congr_left
  intro _
  let f : Fin (m+1) → Vec (n+1) :=
    Fin.cons (Slack.low n) (fun i => Fin.cons (-b i) (A i))
  change (∀ i, realVec (f i) ⬝ᵥ y ≤ ((0:ℚ):ℝ)) ↔ _
  have hl : realVec (Slack.low n) ⬝ᵥ y = -y 0 := by
    simp [Slack.low,realVec,dotProduct,Fin.sum_univ_succ]
  simp only [f,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,hl,Rat.cast_zero,neg_nonpos]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  simp [realVec,rest,dotProduct,Fin.sum_univ_succ,mul_comm]

lemma include_point {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {x : V n}
    (hx : x ∈ rational_matrix_polyhedron A b) :
    ∃ y ∈ sectionBody A b, 0 < y 0 ∧ rest y = y 0 • x := by
  let t := (1+‖x‖)⁻¹
  let y : V (n+1) := Fin.cons t (t • x)
  have ht : 0 < t := by unfold t; positivity
  have he : y 0 = t := by simp [y]
  have hr : rest y = t • x := by ext; simp [rest,y]
  refine ⟨y,(section_mem _ _ _).mpr ?_,he.symm ▸ ht,by rw [he,hr]⟩
  rw [he,hr]
  refine ⟨⟨ht.le,fun i => ?_⟩,fun j => ?_⟩
  · rw [dotProduct_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((mem_rational_matrix_polyhedron _ _ _).mp hx i) ht.le
  · cases j using Fin.cases with
    | zero =>
      rw [he,abs_of_pos ht]
      exact (inv_le_one_of_one_le₀ (by linarith [_root_.norm_nonneg x] : 1 ≤ 1+‖x‖)).trans (by norm_num)
    | succ j =>
      change |rest y j| ≤ 2
      rw [hr,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht,← Real.norm_eq_abs]
      unfold t
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith [norm_le_pi_norm x j,_root_.norm_nonneg x]

lemma project {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {H : ℕ} {v : Vec (n+1)}
    (hv : realVec v ∈ sectionBody A b) (hw : rationalVector v ≤ H) (hp : 0 < realVec v 0) :
    (realVec v 0)⁻¹ • rest (realVec v) ∈ region (rational_matrix_polyhedron A b) H := by
  have h := (section_mem _ _ _).mp hv
  have ht : ((2:ℝ)^H)⁻¹ ≤ realVec v 0 :=
    positive_gap ((coord_bits v 0).trans hw) (by exact_mod_cast (show (0:ℝ) < v 0 from hp))
  constructor
  · apply (mem_rational_matrix_polyhedron _ _ _).mpr
    intro i
    change realVec (A i) ⬝ᵥ _ ≤ (b i:ℝ)
    rw [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ hp]
    exact h.1.2 i
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),pow_succ]
    have hi := one_div_le_one_div_of_le (by positivity) ht
    rw [one_div,one_div,inv_inv] at hi
    exact mul_le_mul hi (h.2 j.succ) (abs_nonneg _) (by positivity)

lemma at_zero {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty) {y : V (n+1)}
    (hy : y ∈ sectionBody A b) (hz : y 0 = 0) :
    rest y ∈ region (directions (rational_matrix_polyhedron A b)) 0 := by
  have h := (section_mem _ _ _).mp hy
  rw [directions_eq hne]
  constructor
  · apply (mem_rational_matrix_polyhedron _ _ _).mpr
    intro i
    have hi := h.1.2 i
    rw [hz,zero_mul] at hi
    change realVec (A i) ⬝ᵥ rest y ≤ ((0:ℚ):ℝ)
    rwa [Rat.cast_zero]
  · intro j
    simpa only [Nat.zero_add,pow_one] using h.2 j.succ

lemma short_section :
    ∃ π : Polynomial ℕ, ∀ {m n L : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (∀ i j, rational (A i j) ≤ L) → (∀ i, rational (b i) ≤ L) →
      ∃ k : ℕ, ∃ v : Fin k → Vec (n+1),
        sectionBody A b = convexHull ℝ (Set.range fun i => realVec (v i)) ∧
        ∀ i, rationalVector (v i) ≤ π.eval (n+1+(L+3+0+25)) := by
  obtain ⟨π,hπ⟩ := bounded_generators
  refine ⟨π,?_⟩
  intro m n L A b ha hb
  have hw : ∀ i j, rational (homogenize A b i j) ≤ L+3 := by
    simp only [Fin.forall_fin_succ,homogenize,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
      Slack.low,Pi.zero_apply,Cell.neg_size]
    have h0 : rational 0 = 2 := by decide
    have h1 : rational 1 = 3 := by decide
    grind
  obtain ⟨hu,hv⟩ := entries (b:=0) hw
    (fun _ => (show rational 0 ≤ 3 by decide).trans (Nat.le_add_left _ _)) 0
  have hs := bounded (rational_matrix_polyhedron (homogenize A b) 0) 0
  rw [region_eq] at hs
  obtain ⟨k,v,e,w,_⟩ := hπ _ _ _ hu hv hs
  exact ⟨k,v,(region_eq _ _ _).trans e,w⟩

end EllipsoidCut.Grid.Truncate
