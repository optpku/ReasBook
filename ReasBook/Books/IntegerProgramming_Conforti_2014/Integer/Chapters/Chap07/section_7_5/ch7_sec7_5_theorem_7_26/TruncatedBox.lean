/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ScanOptimization

/-! Coordinate truncation for a rational polyhedron. The defining
matrix is used to prove the family bound, not to select the radius at runtime. -/
namespace EllipsoidCut.Grid.Truncate
open EncodingSize FixedQuery Homogeneous
open scoped Matrix
variable {n m : ℕ}

def region (P : Set (V n)) (H : ℕ) :=
  {x ∈ P | ∀ j, |x j| ≤ 2^(H+1)}

def matrix (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin (n+n+m)) (Fin n) ℚ :=
  Matrix.of (Fin.append (signs n) (fun i => A i))

def right (H : ℕ) (b : Fin m → ℚ) : Fin (n+n+m) → ℚ := Fin.append (fun _ => 2^H) b

lemma box (x : V n) (H : ℕ) :
    (∀ j, |x j| ≤ 2^(H+1)) ↔ ∀ i, realVec (signs n i) ⬝ᵥ x ≤ 2^H := by
  have he := box_eq (((2:ℝ)^H)⁻¹ • x)
  simp only [Homogeneous.box,Set.mem_setOf_eq,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (show 0 < ((2:ℝ)^H)⁻¹ by positivity),dotProduct_smul,
    inv_mul_le_iff₀ (show 0 < (2:ℝ)^H by positivity),mul_one] at he
  simpa only [pow_succ] using he

lemma region_eq (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (H : ℕ) :
    region (rational_matrix_polyhedron A b) H =
    rational_matrix_polyhedron (matrix A) (right H b) := by
  ext x
  rw [mem_rational_matrix_polyhedron]
  let f : Fin (n+n+m) → Vec n := Fin.append (signs n) (fun i => A i)
  change (x ∈ rational_matrix_polyhedron A b ∧ ∀ j, |x j| ≤ 2^(H+1)) ↔
    ∀ i, realVec (f i) ⬝ᵥ x ≤ (right H b i:ℝ)
  rw [mem_rational_matrix_polyhedron,box]
  constructor
  · rintro ⟨ha,hb⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [f,right] using hb j
    · rw [show f (Fin.natAdd (n+n) j) = A j by simp [f],right,Fin.append_right]
      exact ha j
  · intro h
    constructor
    · intro j
      have e := h (Fin.natAdd (n+n) j)
      simp only [f,right,Fin.append_right] at e
      exact e
    · intro j
      simpa [f,right] using h (Fin.castAdd m j)

lemma bounded (P : Set (V n)) (H : ℕ) : Bornology.IsBounded (region P H) :=
  isBounded_iff_forall_norm_le.mpr ⟨2^(H+1),fun _ hx =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by simpa using hx.2 j⟩

lemma power_width (H : ℕ) : rational (2^H) ≤ H+3 := by
  simpa [Cell.natural,Cell.read] using
    (Cell.nat_safe (m:=2^H) (s:=H+3) (by rw [Nat.size_pow])).1

lemma entries {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {L : ℕ}
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L) (H : ℕ) :
    (∀ i j, rational (matrix A i j) ≤ L+H+25) ∧
    (∀ i, rational (right (n:=n) H b i) ≤ L+H+25) := by
  constructor
  · intro i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [matrix,Matrix.of_apply,Fin.append_left]
      have := sign_bits k j
      omega
    · simp only [matrix,Matrix.of_apply,Fin.append_right]
      exact (ha k j).trans (by omega)
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [right,Fin.append_left]
      exact (power_width H).trans (by omega)
    · rw [right,Fin.append_right]
      exact (hb k).trans (by omega)

lemma region_family {ι : Type*} {len dim H : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hh : Rate len H) :
    IsWellDescribedFamily len dim (fun i => region (P i) (H i)) := by
  obtain ⟨π,hπ⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hl : Rate len len := Rate.small fun _ => le_rfl
  obtain ⟨p,hp⟩ := ((hl.eval π).add hh).add (Rate.const len 25)
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨p,fun i => ?_⟩
  obtain ⟨hd,m,A,b,e,ha,hb⟩ := hπ i
  obtain ⟨hu,hv⟩ := entries ha hb (H i)
  rw [e]
  exact ⟨hd,_,_,_,region_eq A b (H i),fun j k => (hu j k).trans (hp i),
    fun j => (hv j).trans (hp i)⟩

def directions (P : Set (V n)) :=
  {d : V n | ∀ z ∈ P, ∀ t : ℝ, 0 ≤ t → z+t • d ∈ P}

lemma directions_eq {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty) :
    directions (rational_matrix_polyhedron A b) = rational_matrix_polyhedron A 0 := by
  obtain ⟨z,hz⟩ := hne
  ext d
  rw [mem_rational_matrix_polyhedron]
  constructor
  · intro h i
    change realVec (A i) ⬝ᵥ d ≤ ((0:ℚ):ℝ)
    rw [Rat.cast_zero]
    apply Slack.slope (u:=realVec (A i) ⬝ᵥ z) (w:=(b i:ℝ))
    intro t ht
    rw [← smul_eq_mul,← dotProduct_smul,← dotProduct_add]
    exact (mem_rational_matrix_polyhedron _ _ _).mp (h z hz t ht) i
  · intro h x hx t ht
    apply (mem_rational_matrix_polyhedron _ _ _).mpr
    intro i
    have hi : realVec (A i) ⬝ᵥ d ≤ ((0:ℚ):ℝ) := h i
    rw [Rat.cast_zero] at hi
    change realVec (A i) ⬝ᵥ (x+t • d) ≤ (b i:ℝ)
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hi)).trans
      ((mem_rational_matrix_polyhedron _ _ _).mp hx i)

end EllipsoidCut.Grid.Truncate
