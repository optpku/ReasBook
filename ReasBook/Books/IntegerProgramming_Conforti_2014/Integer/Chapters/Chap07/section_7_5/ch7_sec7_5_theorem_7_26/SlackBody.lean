/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ScanWidth
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_26

/-! The phase-I polytope 0 ≤ t ≤ 1, Ax ≤ b + t. Nonempty systems
yield strict feasibility here even for a zero-dimensional original face. -/
namespace EllipsoidCut.Grid.Slack
open EncodingSize FixedQuery
open Homogeneous
open scoped Matrix
variable {n m : ℕ}

def row (a : Vec n) : Vec (n+1) := Fin.cons (-1) a
def low (n : ℕ) : Vec (n+1) := Fin.cons (-1) 0
def high (n : ℕ) : Vec (n+1) := Fin.cons 1 0

def matrix (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin (m+2)) (Fin (n+1)) ℚ :=
  Matrix.of (Fin.cons (low n) (Fin.cons (high n) (fun i => row (A i))))
def right (b : Fin m → ℚ) : Fin (m+2) → ℚ := Fin.cons 0 (Fin.cons 1 b)
def body (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  rational_matrix_polyhedron (matrix A) (right b)

lemma row_dot (a : Vec n) (y : V (n+1)) :
    realVec (row a) ⬝ᵥ y = -y 0+realVec a ⬝ᵥ rest y := by
  simp [realVec,row,rest,dotProduct,Fin.sum_univ_succ]

lemma mem (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (y : V (n+1)) :
    y ∈ body A b ↔ 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ ∀ i, realVec (A i) ⬝ᵥ rest y ≤ (b i:ℝ)+y 0 := by
  rw [body,mem_rational_matrix_polyhedron]
  let f : Fin (m+2) → Vec (n+1) := Fin.cons (low n) (Fin.cons (high n) (fun i => row (A i)))
  change (∀ i, realVec (f i) ⬝ᵥ y ≤
    (right b i:ℝ)) ↔ _
  have hl : realVec (low n) ⬝ᵥ y = -y 0 := by simp [low,realVec,dotProduct,Fin.sum_univ_succ]
  have hh : realVec (high n) ⬝ᵥ y = y 0 := by simp [high,realVec,dotProduct,Fin.sum_univ_succ]
  simp only [f,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,right,hl,hh,row_dot,
    Rat.cast_zero,Rat.cast_one,neg_nonpos,neg_add_le_iff_le_add,add_comm]

lemma full {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty) : (interior (body A b)).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  let R := fun i => {y : V (n+1) | realVec (A i) ⬝ᵥ rest y < (b i:ℝ)+y 0}
  let S := {y : V (n+1) | 0 < y 0} ∩ {y : V (n+1) | y 0 < 1} ∩ ⋂ i, R i
  have ho : IsOpen S :=
    ((isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) continuous_const)).inter (isOpen_iInter_of_finite
        fun i => isOpen_lt (by unfold dotProduct rest; fun_prop) (by fun_prop))
  have hs : S ⊆ body A b := by
    intro y hy
    exact (mem A b y).mpr ⟨le_of_lt hy.1.1,le_of_lt hy.1.2,
      fun i => le_of_lt (Set.mem_iInter.mp hy.2 i)⟩
  let z : V (n+1) := Fin.cons (1/2) x
  refine ⟨z,interior_maximal hs ho ⟨⟨?_,?_⟩,Set.mem_iInter.mpr (fun i => ?_)⟩⟩
  · change 0 < z 0; norm_num [z]
  · change z 0 < 1; norm_num [z]
  · change realVec (A i) ⬝ᵥ rest z < (b i:ℝ)+z 0
    rw [show rest z = x by funext; simp [rest,z]]
    exact lt_of_le_of_lt ((mem_rational_matrix_polyhedron _ _ _).mp hx i)
      (lt_add_of_pos_right _ (by norm_num [z]))

lemma closed (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsClosed (rational_matrix_polyhedron A b) := by
  have e : rational_matrix_polyhedron A b =
      ⋂ i, {x : V n | realVec (A i) ⬝ᵥ x ≤ (b i:ℝ)} := by
    ext x
    rw [mem_rational_matrix_polyhedron,Set.mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun i => isClosed_le (by unfold dotProduct; fun_prop) continuous_const

lemma slope {u v w : ℝ} (h : ∀ t : ℝ, 0 ≤ t → u+t*v ≤ w) : v ≤ 0 := by
  by_contra! hv
  have he := h ((|w-u|+1)/v) (by positivity)
  rw [div_mul_cancel₀ _ hv.ne'] at he
  linarith [le_abs_self (w-u)]

lemma bounded {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    (hb : Bornology.IsBounded (rational_matrix_polyhedron A b)) :
    Bornology.IsBounded (body A b) := by
  obtain ⟨x,hx⟩ := hne
  apply (closed_convex_isBounded_iff_not_containsRay (closed (matrix A) (right b))
    (convex_polyhedron_le_set_local _ _)).mpr
  rintro ⟨y,d,hd,hy⟩
  have h (t : ℝ) (ht : 0 ≤ t) := (mem A b _).mp (hy t ht)
  have h0 : d 0 = 0 := by
    have hu := slope (u:=y 0) (v:=d 0) (w:=1) (fun t ht => (h t ht).2.1)
    have hl := slope (u:= -y 0) (v:= -d 0) (w:=0) (fun t ht => by
      have hh : 0 ≤ y 0 + t*d 0 := (h t ht).1
      linarith)
    linarith
  have hn : rest d ≠ 0 := by
    intro he
    apply hd
    funext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun he j
  apply (closed_convex_isBounded_iff_not_containsRay (closed A b)
    (convex_polyhedron_le_set_local _ _)).mp hb
  refine ⟨x,rest d,hn,fun t ht => (mem_rational_matrix_polyhedron _ _ _).mpr (fun i => ?_)⟩
  have hs : realVec (A i) ⬝ᵥ rest d ≤ 0 := by
    apply slope (u:=realVec (A i) ⬝ᵥ rest y) (w:=(b i:ℝ)+y 0)
    intro r hr
    have he := (h r hr).2.2 i
    rw [show rest (y+r • d) = rest y+r • rest d from rfl,dotProduct_add,
      dotProduct_smul,smul_eq_mul,Pi.add_apply,Pi.smul_apply,h0,smul_zero,add_zero] at he
    exact he
  change realVec (A i) ⬝ᵥ (x+t • rest d) ≤ (b i:ℝ)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hs)).trans
    ((mem_rational_matrix_polyhedron A b x).mp hx i)

end EllipsoidCut.Grid.Slack
