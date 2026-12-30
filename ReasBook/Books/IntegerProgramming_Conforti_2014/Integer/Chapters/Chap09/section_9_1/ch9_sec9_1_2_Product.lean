/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Interval

/-! A coordinatewise solution for rational boxes in any dimension. Input
rows need not be sorted or normalized. Repeated and zero rows are allowed.
All computations concern the actual input matrix and right-hand side. -/

namespace FlatnessBits.Product

open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Each inequality involves at most one coordinate. -/
def Axis : Prop := ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → k = j

def column (j : Fin n) : Matrix (Fin m) (Fin 1) ℚ := Matrix.of fun i _ ↦ A i j
def right (j : Fin n) (i : Fin m) : ℚ := if A i j = 0 then 0 else b i

def lower (j : Fin n) := Interval.lo (column A j) (right A b j)
def upper (j : Fin n) := Interval.hi (column A j) (right A b j)
def candidate (j : Fin n) : ℤ := ⌈lower A b j⌉
def missed := Finset.univ.filter (fun j ↦ upper A b j < (candidate A b j : ℚ))
def axis (j : Fin n) : Fin n → ℤ := fun k ↦ if k = j then 1 else 0

/-- Select the first coordinate whose closed interval contains no integer.
Otherwise return all left endpoints rounded up. -/
def answer : Sum (Fin n → ℤ) (Fin n → ℤ) :=
  if h : (missed A b).Nonempty then .inr (axis ((missed A b).min' h))
  else .inl (candidate A b)

variable (ha : Axis A) (hne : (rational_matrix_polyhedron A b).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b))

include ha in
private theorem row (i : Fin m) (j : Fin n) (hij : A i j ≠ 0) (x : Fin n → ℝ) :
    (A.map (Rat.castHom ℝ) *ᵥ x) i = x j * (A i j : ℝ) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro k _ hkj
    have hk : A i k = 0 := by
      by_contra h
      exact hkj (ha i j k hij h)
    simp [hk]
  · simp

include ha hne in
theorem separates (x : Fin n → ℝ) :
    x ∈ rational_matrix_polyhedron A b ↔
      ∀ j, (fun _ : Fin 1 ↦ x j) ∈
        rational_matrix_polyhedron (column A j) (right A b j) := by
  rw [mem_rational_matrix_polyhedron]
  constructor
  · intro h j
    rw [Interval.rows]
    intro i
    by_cases hij : A i j = 0
    · simp [column, right, hij]
    · have hh := h i
      rw [row A ha i j hij x] at hh
      simpa [column, right, hij] using hh
  · intro h i
    by_cases hs : ∃ j, A i j ≠ 0
    · obtain ⟨j,hij⟩ := hs
      rw [row A ha i j hij x]
      simpa [column,right,hij] using ((Interval.rows _ _ _).mp (h j)) i
    · push Not at hs
      obtain ⟨y,hy⟩ := hne
      rw [mem_rational_matrix_polyhedron] at hy
      simpa [Matrix.mulVec,dotProduct,hs] using hy i

include ha hne in
theorem projection (j : Fin n) :
    rational_matrix_polyhedron (column A j) (right A b j) =
      (fun x : Fin n → ℝ ↦ fun _ : Fin 1 ↦ x j) '' rational_matrix_polyhedron A b := by
  ext t
  constructor
  · intro ht
    obtain ⟨x,hx⟩ := hne
    let y := Function.update x j (t 0)
    have eq : (fun _ : Fin 1 ↦ y j) = t := by
      funext i
      fin_cases i
      simp [y]
    refine ⟨y, (separates A b ha ⟨x,hx⟩ y).mpr ?_, eq⟩
    intro k
    by_cases h : k = j
    · subst k
      rw [eq]
      exact ht
    · simpa [y,h] using (separates A b ha ⟨x,hx⟩ x).mp hx k
  · rintro ⟨x,hx,rfl⟩
    exact (separates A b ha hne x).mp hx j

include ha hne hc in
theorem bounds (x : Fin n → ℝ) :
    x ∈ rational_matrix_polyhedron A b ↔
      ∀ j, (lower A b j : ℝ) ≤ x j ∧ x j ≤ (upper A b j : ℝ) := by
  rw [separates A b ha hne]
  apply forall_congr'
  intro j
  have hn := hne.image (fun x : Fin n → ℝ ↦ fun _ : Fin 1 ↦ x j)
  have hk := hc.image (show Continuous (fun x : Fin n → ℝ ↦ fun _ : Fin 1 ↦ x j) by fun_prop)
  rw [← projection A b ha hne j] at hn hk
  exact Interval.endpoints _ _ hn hk (fun _ : Fin 1 ↦ x j)

include ha hne hc in
theorem feasible_iff : contains_integral_point (rational_matrix_polyhedron A b) ↔
    ¬(missed A b).Nonempty := by
  rw [contains_integral_point_iff]
  constructor
  · rintro ⟨z,hz⟩ ⟨j,hj⟩
    obtain ⟨hl,hu⟩ := (bounds A b ha hne hc _).mp hz j
    simp only [Function.comp_apply] at hl hu
    have hz' : candidate A b j ≤ z j := Int.ceil_le.mpr (by exact_mod_cast hl)
    exact (not_lt.mpr (le_trans (by exact_mod_cast hz' : (candidate A b j : ℚ) ≤ z j)
      (by exact_mod_cast hu : (z j : ℚ) ≤ upper A b j))) (Finset.mem_filter.mp hj).2
  · intro h
    refine ⟨candidate A b, (bounds A b ha hne hc _).mpr ?_⟩
    intro j
    simp only [Function.comp_apply]
    have he : (candidate A b j : ℚ) ≤ upper A b j :=
      le_of_not_gt fun hg ↦ h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩
    exact ⟨by unfold candidate; exact_mod_cast Int.le_ceil (lower A b j), by exact_mod_cast he⟩


include ha hne hc in
theorem narrow (j : Fin n) (hj : j ∈ missed A b) :
    directional_width (rational_matrix_polyhedron A b) (axis j) < 1 := by
  let f := integral_direction_linear_form (axis j)
  let P := rational_matrix_polyhedron A b
  have eq (x : Fin n → ℝ) : f x = x j := by
    simp [f,integral_direction_linear_form,axis,dotProduct,ite_mul]
  have hu : sSup (f '' P) ≤ (upper A b j : ℝ) := by
    apply csSup_le (hne.image f)
    rintro _ ⟨x,hx,rfl⟩
    rw [eq]
    exact ((bounds A b ha hne hc x).mp hx j).2
  have hl : (lower A b j : ℝ) ≤ sInf (f '' P) := by
    apply le_csInf (hne.image f)
    rintro _ ⟨x,hx,rfl⟩
    rw [eq]
    exact ((bounds A b ha hne hc x).mp hx j).1
  have hw : (upper A b j : ℝ) < (lower A b j : ℝ) + 1 := by
    have h : upper A b j < (⌈lower A b j⌉ : ℚ) := (Finset.mem_filter.mp hj).2
    exact_mod_cast h.trans (Int.ceil_lt_add_one (lower A b j))
  change sSup (f '' P) - sInf (f '' P) < 1
  linarith

private theorem bound (j : Fin n) : 1 ≤ flat_direction_bound n := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := j.isLt; omega)
  unfold flat_direction_bound
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn (by linarith))
    (Real.one_le_rpow (by norm_num) (by positivity))

include ha hne hc in
theorem answer_spec :
    ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b)),
      c.map (fun z ↦ z.val) (fun d ↦ d.val) = answer A b := by
  unfold answer
  split
  · rename_i h
    let j := (missed A b).min' h
    refine ⟨.inr ⟨axis j, ?_, ?_⟩, rfl⟩
    · intro hz
      have := congrFun hz j
      simp [axis] at this
    · exact (narrow A b ha hne hc j (Finset.min'_mem _ h)).le.trans (bound j)
  · rename_i h
    refine ⟨.inl ⟨candidate A b,(bounds A b ha hne hc _).mpr ?_⟩,rfl⟩
    intro j
    simp only [Function.comp_apply]
    have he : (candidate A b j : ℚ) ≤ upper A b j :=
      le_of_not_gt fun hg ↦ h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩
    exact ⟨by unfold candidate; exact_mod_cast Int.le_ceil (lower A b j), by exact_mod_cast he⟩

include ha hne hc in
theorem certified :
    ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b)),
      encodeCertificate c = encodeAnswer (answer A b) := by
  obtain ⟨c,hc⟩ := answer_spec A b ha hne hc
  exact ⟨c, congrArg encodeAnswer hc⟩

end FlatnessBits.Product
