/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_boxes

/-! Rational interval reconstruction with an arbitrary number of inequalities.
The endpoint formulas, rounding data and answer are executable. These proofs
are functional correctness results, with no claim about machine time. -/

namespace FlatnessBits.Interval

open FlatnessGeometry FlatnessSupport
open scoped Matrix
variable {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ)

def lowers := (Finset.univ.filter (fun i ↦ A i 0 < 0)).image (fun i ↦ b i / A i 0)
def uppers := (Finset.univ.filter (fun i ↦ 0 < A i 0)).image (fun i ↦ b i / A i 0)

def lo : ℚ := if h : (lowers A b).Nonempty then (lowers A b).max' h else 0
def hi : ℚ := if h : (uppers A b).Nonempty then (uppers A b).min' h else 0

theorem rows (x : Fin 1 → ℝ) :
    x ∈ rational_matrix_polyhedron A b ↔ ∀ i, x 0 * (A i 0 : ℝ) ≤ (b i : ℝ) := by
  rw [mem_rational_matrix_polyhedron]
  simp [Pi.le_def, Matrix.mulVec, dotProduct, mul_comm]

variable (hne : (rational_matrix_polyhedron A b).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b))

include hne hc in
theorem both : (lowers A b).Nonempty ∧ (uppers A b).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  rw [rows] at hx
  have h := hc.image (continuous_apply (0 : Fin 1))
  constructor
  · by_contra hn
    obtain ⟨r, hr⟩ := h.bddBelow
    let t := min (x 0) r - 1
    have ht : (fun _ : Fin 1 ↦ t) ∈ rational_matrix_polyhedron A b := by
      rw [rows]
      intro i
      have hA : 0 ≤ A i 0 := by
        by_contra! hi
        exact hn ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
      exact (mul_le_mul_of_nonneg_right (show t ≤ x 0 by unfold t; linarith [min_le_left (x 0) r])
        (by exact_mod_cast hA : 0 ≤ (A i 0 : ℝ))).trans (hx i)
    have hrt : r ≤ t := hr ⟨_,ht,rfl⟩
    unfold t at hrt
    linarith [min_le_right (x 0) r]
  · by_contra hn
    obtain ⟨r, hr⟩ := h.bddAbove
    let t := max (x 0) r + 1
    have ht : (fun _ : Fin 1 ↦ t) ∈ rational_matrix_polyhedron A b := by
      rw [rows]
      intro i
      have hA : A i 0 ≤ 0 := by
        by_contra! hi
        exact hn ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
      exact (mul_le_mul_of_nonpos_right (show x 0 ≤ t by unfold t; linarith [le_max_left (x 0) r])
        (by exact_mod_cast hA : (A i 0 : ℝ) ≤ 0)).trans (hx i)
    have hrt : t ≤ r := hr ⟨_,ht,rfl⟩
    unfold t at hrt
    linarith [le_max_right (x 0) r]

include hne hc in
theorem endpoints (x : Fin 1 → ℝ) : x ∈ rational_matrix_polyhedron A b ↔
    (lo A b : ℝ) ≤ x 0 ∧ x 0 ≤ (hi A b : ℝ) := by
  obtain ⟨hl,hu⟩ := both A b hne hc
  obtain ⟨y,hy⟩ := hne
  rw [rows] at hy ⊢
  rw [lo,hi,dif_pos hl,dif_pos hu]
  constructor
  · intro h
    constructor
    · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (Finset.max'_mem _ hl)
      rw [← e, Rat.cast_div, div_le_iff_of_neg (by exact_mod_cast (Finset.mem_filter.mp hi).2 :
        (A i 0 : ℝ) < 0)]
      exact h i
    · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (Finset.min'_mem _ hu)
      rw [← e, Rat.cast_div, le_div_iff₀ (by exact_mod_cast (Finset.mem_filter.mp hi).2 :
        0 < (A i 0 : ℝ))]
      exact h i
  · rintro ⟨h₁,h₂⟩ i
    rcases lt_trichotomy (A i 0) 0 with h | h | h
    · have hq : b i / A i 0 ≤ (lowers A b).max' hl :=
        Finset.le_max' (lowers A b) (b i / A i 0) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
      rw [← div_le_iff_of_neg (by exact_mod_cast h : (A i 0 : ℝ) < 0)]
      exact le_trans (by exact_mod_cast hq) h₁
    · simpa [h] using hy i
    · have hq : (uppers A b).min' hu ≤ b i / A i 0 :=
        Finset.min'_le (uppers A b) (b i / A i 0) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
      rw [← le_div_iff₀ (by exact_mod_cast h : 0 < (A i 0 : ℝ))]
      exact le_trans h₂ (by exact_mod_cast hq)

variable (hf : (interior (rational_matrix_polyhedron A b)).Nonempty)

include hc hf in
theorem strict : lo A b < hi A b := by
  obtain ⟨x,hx⟩ := hf
  let f : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  have he : f (x 0) = x := by funext i; fin_cases i; rfl
  have hmem : x 0 ∈ f ⁻¹' interior (rational_matrix_polyhedron A b) := by
    rw [Set.mem_preimage,he]
    exact hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.preimage (by unfold f; fun_prop : Continuous f)) _ hmem
  have ht : x 0 + r/2 ∈ Metric.ball (x 0) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hn := Set.nonempty_of_mem (interior_subset hx)
  have hl := ((endpoints A b hn hc x).mp (interior_subset hx)).1
  have hu : x 0 + r/2 ≤ (hi A b : ℝ) :=
    ((endpoints A b hn hc _).mp (interior_subset (hs ht))).2
  exact_mod_cast (show (lo A b : ℝ) < (hi A b : ℝ) by linarith)


def center : Fin 1 → ℚ := fun _ ↦ (lo A b + hi A b) / 2
def outer : Matrix (Fin 1) (Fin 1) ℚ :=
  (hi A b - lo A b)⁻¹ • (1 : Matrix _ _ ℚ)
def rounded : Bits := system (innerMatrix (outer A b)) (center A b)

private theorem norm1 (x : Fin 1 → ℝ) : euclideanNorm x = |x 0| := by
  apply (sq_eq_sq₀ (euclideanNorm_nonneg _) (abs_nonneg _)).mp
  rw [← dotProduct_self_eq_euclideanNorm_sq, sq_abs]
  simp [dotProduct,sq]

include hc hf in
theorem inner_exact : E (innerMatrix (outer A b)) (center A b) =
    rational_matrix_polyhedron A b := by
  have hd : 0 < (hi A b : ℝ) - (lo A b : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast strict A b hc hf)
  ext x
  rw [outer,innerMatrix,smul_smul,HalfBox.scaled_mem,norm1,
    endpoints A b (hf.mono interior_subset) hc]
  simp only [Pi.sub_apply,center]
  push_cast
  rw [abs_of_pos (by positivity), mul_comm (1 + 1 : ℝ), mul_assoc, inv_mul_le_iff₀ (by positivity), mul_one]
  rw [mul_comm (1+1 : ℝ), ← le_div_iff₀ (by norm_num : (0 : ℝ) < 1 + 1), abs_le]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨hl,hu⟩
    constructor <;> linarith

include hc hf in
theorem sandwich : IsUnit (outer A b).det ∧
    E (innerMatrix (outer A b)) (center A b) ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E (outer A b) (center A b) := by
  have hd := sub_pos.mpr (strict A b hc hf)
  refine ⟨?_, (inner_exact A b hc hf).le, ?_⟩
  · rw [outer, Matrix.det_smul, Matrix.det_one, isUnit_iff_ne_zero]
    positivity
  · rw [← inner_exact A b hc hf]
    intro x hx
    rw [innerMatrix, outer, smul_smul, HalfBox.scaled_mem] at hx
    rw [outer,HalfBox.scaled_mem]
    rw [Rat.cast_mul, abs_mul,mul_assoc] at hx
    norm_num at hx ⊢
    linarith

include hc hf in
theorem produces_sandwich {p : Solver} (hp : p.Produces (system A b) (rounded A b)) :
    ∃ (C : Matrix (Fin 1) (Fin 1) ℚ) (a : Fin 1 → ℚ), IsUnit C.det ∧
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      p.Produces (system A b) (system (innerMatrix C) a) := by
  obtain ⟨hC,hi,ho⟩ := sandwich A b hc hf
  exact ⟨outer A b,center A b,hC,hi,ho,hp⟩


/-- The first integer at or above the lower bound is the only candidate needed. -/
def answer : Sum (Fin 1 → ℤ) (Fin 1 → ℤ) :=
  if (⌈lo A b⌉ : ℚ) ≤ hi A b then .inl (fun _ ↦ ⌈lo A b⌉) else .inr (fun _ ↦ 1)

include hne hc in
theorem feasible_iff : contains_integral_point (rational_matrix_polyhedron A b) ↔
    (⌈lo A b⌉ : ℚ) ≤ hi A b := by
  rw [contains_integral_point_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨hl,hu⟩ := (endpoints A b hne hc _).mp h
    simp only [Function.comp_apply] at hl hu
    have hz : ⌈lo A b⌉ ≤ z 0 := Int.ceil_le.mpr (by exact_mod_cast hl)
    exact le_trans (by exact_mod_cast hz : (⌈lo A b⌉ : ℚ) ≤ z 0) (by exact_mod_cast hu)
  · intro h
    refine ⟨fun _ ↦ ⌈lo A b⌉, (endpoints A b hne hc _).mpr ?_⟩
    simp only [Function.comp_apply]
    exact ⟨by exact_mod_cast Int.le_ceil (lo A b), by exact_mod_cast h⟩

include hne hc in
theorem answer_spec :
    ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b)),
      c.map (fun z ↦ z.val) (fun d ↦ d.val) = answer A b := by
  unfold answer
  split
  · rename_i h
    refine ⟨.inl ⟨fun _ ↦ ⌈lo A b⌉, (endpoints A b hne hc _).mpr ?_⟩, rfl⟩
    simp only [Function.comp_apply]
    exact ⟨by exact_mod_cast Int.le_ceil (lo A b), by exact_mod_cast h⟩
  · rename_i h
    let d : Fin 1 → ℤ := fun _ ↦ 1
    let f := integral_direction_linear_form d
    let P := rational_matrix_polyhedron A b
    have eq (x : Fin 1 → ℝ) : f x = x 0 := by
      simp [f,integral_direction_linear_form,d,dotProduct]
    have hu : sSup (f '' P) ≤ (hi A b : ℝ) := by
      apply csSup_le (hne.image f)
      rintro _ ⟨x,hx,rfl⟩
      rw [eq]
      exact ((endpoints A b hne hc x).mp hx).2
    have hl : (lo A b : ℝ) ≤ sInf (f '' P) := by
      apply le_csInf (hne.image f)
      rintro _ ⟨x,hx,rfl⟩
      rw [eq]
      exact ((endpoints A b hne hc x).mp hx).1
    have hw : (hi A b : ℝ) < (lo A b : ℝ) + 1 := by
      exact_mod_cast lt_trans (lt_of_not_ge h) (Int.ceil_lt_add_one (lo A b))
    refine ⟨.inr ⟨d, ?_, ?_⟩, rfl⟩
    · intro hz
      have := congrFun hz 0
      simp [d] at this
    · change sSup (f '' P) - sInf (f '' P) ≤ flat_direction_bound 1
      norm_num [flat_direction_bound]
      linarith

theorem rounding_of_emission {p : Solver}
    (h : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
       (interior (rational_matrix_polyhedron A b)).Nonempty →
       IsCompact (rational_matrix_polyhedron A b) →
       p.Produces (system A b) (rounded A b)) : RoundingCorrect p 1 := by
  intro m A b hf hc
  exact produces_sandwich A b hc hf (h A b hf hc)

end FlatnessBits.Interval
