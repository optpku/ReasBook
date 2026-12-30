/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Analysis.LocallyConvex.Separation
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_28
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_12.ch3_sec3_12_theorem_3_37.Recession
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_2.ch6_sec6_2_theorem_6_5
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_2.ch6_sec6_2_example_6_9
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_2.ch6_sec6_2_theorem_6_12

open scoped BigOperators CornerPolyhedronNotation Matrix

namespace IntersectionCut

variable {n p k : ℕ}

/-- The unrestricted ambient image of the nonnegative ray-coordinate orthant under
`corner_point xbar rays`. -/
def basis_relaxation
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  corner_point xbar rays '' {coeffs : Fin k → ℝ | ∀ j : Fin k, 0 ≤ coeffs j}

/-- Membership in `basis_relaxation xbar rays` means that the ambient point is represented by a
nonnegative ray coefficient vector. -/
theorem mem_basis_relaxation_iff
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (x : Fin n → ℝ) :
    x ∈ basis_relaxation xbar rays ↔
      ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          corner_point xbar rays coeffs = x := Iff.rfl

/-- Helper for Exercise 6.6: moving along a single ray coordinate produces the expected translated
ray point. -/
lemma cornerPoint_smul_single
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k)
    (t : ℝ) :
    corner_point xbar rays (t • Pi.single j (1 : ℝ)) = xbar + t • rays j := by
  classical
  -- Collapse the finite ray sum to the unique active coordinate.
  rw [corner_point_def]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _hi hij
    simp [hij]
  · simp

/-- Helper for Exercise 6.6: if a basis-relaxation point lies outside `interior C`, then every
nonnegative witness satisfies the intersection-cut inequality. -/
lemma basisRelaxationPoint_mem_cutRegion_of_not_mem_interior
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    {coeffs : Fin k → ℝ}
    (hcoeffs_nonneg : ∀ j : Fin k, 0 ≤ coeffs j)
    (hnot_mem : corner_point xbar rays coeffs ∉ interior C) :
    1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs := by
  by_contra hcut
  have hcut_lt : intersection_cut_coeff C xbar rays ⬝ᵥ coeffs < 1 :=
    lt_of_not_ge hcut
  rcases existsAdmissibleParametersWithStrictWeightSum
      C xbar rays coeffs hxbar_mem hcoeffs_nonneg hcut_lt with
    ⟨t, ht, hweight_sum_lt_one⟩
  have ht_pos : ∀ j : Fin k, 0 < t j := fun j ↦ (ht j).1
  have ht_mem : ∀ j : Fin k, xbar + t j • rays j ∈ C := fun j ↦ (ht j).2
  have hcorner_mem : corner_point xbar rays coeffs ∈ interior C := by
    -- Reuse the Section 6.2 affine normal form and strict-weight interior lemma directly.
    rw [cornerPoint_eq_weightedAdmissibleCombination xbar rays coeffs t
      (fun j ↦ ne_of_gt (ht_pos j))]
    refine weightedCombination_memInterior_of_sum_lt_one
      C xbar hC_convex hxbar_mem
      (fun j : Fin k ↦ coeffs j / t j)
      (fun j : Fin k ↦ xbar + t j • rays j) ?_ hweight_sum_lt_one ht_mem
    intro j
    exact div_nonneg (hcoeffs_nonneg j) (ht_pos j).le
  exact hnot_mem hcorner_mem

/-- Helper for Exercise 6.6: a strict cut slack forces the represented basis-relaxation point
into `interior C`. -/
lemma basisRelaxationPoint_mem_interior_of_cut_lt_one
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    {coeffs : Fin k → ℝ}
    (hcoeffs_nonneg : ∀ j : Fin k, 0 ≤ coeffs j)
    (hcut_lt : intersection_cut_coeff C xbar rays ⬝ᵥ coeffs < 1) :
    corner_point xbar rays coeffs ∈ interior C := by
  -- Contrapose the outside-`interior C` cut-validity lemma proved just above.
  by_contra hnot_mem
  exact not_lt_of_ge
    (basisRelaxationPoint_mem_cutRegion_of_not_mem_interior
      C xbar rays hC_convex hxbar_mem hcoeffs_nonneg hnot_mem)
    hcut_lt

/-- Helper for Exercise 6.6: splitting a witness into its positive-cut and zero-cut parts preserves
the coefficient vector, carries all cut weight on the positive part, and separates the ambient ray
sum accordingly. -/
lemma splitCoeffIntoPositiveCutAndZeroCutParts
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ) :
    let positivePart : Fin k → ℝ :=
      fun j ↦ if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j
    let zeroPart : Fin k → ℝ :=
      fun j ↦ if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0
    positivePart + zeroPart = coeffs ∧
      intersection_cut_coeff C xbar rays ⬝ᵥ positivePart =
        intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
      intersection_cut_coeff C xbar rays ⬝ᵥ zeroPart = 0 ∧
      corner_point xbar rays coeffs =
        corner_point xbar rays positivePart + ∑ j : Fin k, zeroPart j • rays j := by
  classical
  -- Split every coordinate according to whether its cut coefficient vanishes.
  dsimp
  constructor
  · funext j
    by_cases hj : intersection_cut_coeff C xbar rays j = 0
    · simp [hj]
    · simp [hj]
  constructor
  · -- The positive part retains every nonzero-cut contribution to the dot product.
    simp [dotProduct]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    by_cases hj0 : intersection_cut_coeff C xbar rays j = 0
    · simp [hj0]
    · simp [hj0]
  constructor
  · -- Every coordinate of the zero part is annihilated by its zero cut coefficient.
    simp [dotProduct]
    refine Finset.sum_eq_zero ?_
    intro j _hj
    by_cases hj0 : intersection_cut_coeff C xbar rays j = 0
    · simp [hj0]
    · simp [hj0]
  · -- Expanding `corner_point` reduces the claim to the pointwise split of the ray sum.
    rw [corner_point_def, corner_point_def]
    have hsplit :
        ∑ j : Fin k, coeffs j • rays j =
          (∑ j : Fin k,
            (if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j) +
          ∑ j : Fin k,
            (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j := by
      calc
        ∑ j : Fin k, coeffs j • rays j =
            ∑ j : Fin k, (((if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) +
              (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0)) • rays j) := by
                refine Finset.sum_congr rfl ?_
                intro j _hj
                by_cases hj0 : intersection_cut_coeff C xbar rays j = 0
                · simp [hj0]
                · simp [hj0]
        _ = ∑ j : Fin k,
              ((if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j +
                (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _hj
                  rw [add_smul]
        _ =
            (∑ j : Fin k,
              (if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j) +
            ∑ j : Fin k,
              (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j := by
                rw [Finset.sum_add_distrib]
    calc
      xbar + ∑ j : Fin k, coeffs j • rays j =
          xbar +
            ((∑ j : Fin k,
                (if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j) +
              ∑ j : Fin k,
                (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j) := by
                rw [hsplit]
      _ =
          (xbar +
              ∑ j : Fin k,
                (if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j) +
            ∑ j : Fin k,
              (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j := by
                rw [add_assoc]

/-- Helper for Exercise 6.6: every basis-relaxation point outside `interior C` already satisfies
the exercise's cut-side existential description. -/
lemma basisRelaxationDiffInterior_subset_cutDescription
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C) :
    basis_relaxation xbar rays \ interior C ⊆
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} := by
  intro x hx
  rcases hx with ⟨hx_basis, hx_not_interior⟩
  rcases (mem_basis_relaxation_iff xbar rays x).mp hx_basis with
    ⟨coeffs, hcoeffs_nonneg, rfl⟩
  -- Unpack the basis-relaxation witness and apply the outside-`interior C` cut inequality.
  refine ⟨coeffs, hcoeffs_nonneg, ?_, rfl⟩
  exact basisRelaxationPoint_mem_cutRegion_of_not_mem_interior
    C xbar rays hC_convex hxbar_mem hcoeffs_nonneg hx_not_interior

/-- Helper for Exercise 6.6: the ray matrix realizes the linear part of `corner_point`. -/
lemma rayMatrix_mulVec_eq_raySum
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ) :
    (fun i j ↦ rays j i) *ᵥ coeffs = ∑ j : Fin k, coeffs j • rays j := by
  -- Compare both sides coordinatewise and expand the matrix-vector product.
  ext i
  simpa [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]

/-- Helper for Exercise 6.6: every finitely presented polyhedron in `ℝ^n` is closed. -/
lemma isClosed_of_isPolyhedron
    {P : Set (Fin n → ℝ)}
    (hP : is_polyhedron P) :
    IsClosed P := by
  rcases hP with ⟨m, A, b, rfl⟩
  -- Intersect the closed row halfspaces of the defining matrix system.
  rw [show polyhedron_le_set A b = ⋂ i : Fin m, {x : Fin n → ℝ | (A *ᵥ x) i ≤ b i} by
    ext x
    constructor
    · intro hx
      simpa [polyhedron_le_set] using hx
    · intro hx
      simpa [polyhedron_le_set] using hx]
  refine isClosed_iInter ?_
  intro i
  have hcont : Continuous fun x : Fin n → ℝ ↦ (A *ᵥ x) i := by
    exact (continuous_apply i).comp A.mulVecLin.continuous_of_finiteDimensional
  exact isClosed_le hcont continuous_const

/-- Helper for Exercise 6.6: translating a polyhedron by a fixed ambient vector preserves
polyhedrality. -/
lemma translate_isPolyhedron
    (xbar : Fin n → ℝ)
    {P : Set (Fin n → ℝ)}
    (hP : is_polyhedron P) :
    is_polyhedron ((fun z : Fin n → ℝ ↦ xbar + z) '' P) := by
  rcases hP with ⟨m, A, b, rfl⟩
  -- Rewrite the translated set by shifting the right-hand side of the same matrix system.
  refine ⟨m, A, fun i ↦ b i + (A *ᵥ xbar) i, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    intro i
    have hz' :
        ((A *ᵥ xbar) i + (A *ᵥ z) i) ≤ (A *ᵥ xbar) i + b i :=
      add_le_add_right (hz i) ((A *ᵥ xbar) i)
    simpa [Matrix.mulVec_add, add_comm, add_left_comm, add_assoc] using hz'
  · intro hx
    refine ⟨x - xbar, ?_, by ext i <;> simp⟩
    intro i
    have hx' :
        ((A *ᵥ (x - xbar)) i + (A *ᵥ xbar) i) ≤ b i + (A *ᵥ xbar) i := by
      simpa [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, add_comm, add_left_comm,
        add_assoc] using hx i
    linarith

/-- Helper for Exercise 6.6: the ambient cut-description set is polyhedral. -/
lemma cutDescription_isPolyhedron
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ) :
    is_polyhedron
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} := by
  let a : Fin k → ℝ := intersection_cut_coeff C xbar rays
  let H : Set (Fin k → ℝ) := {coeffs | (∀ j : Fin k, 0 ≤ coeffs j) ∧ 1 ≤ a ⬝ᵥ coeffs}
  let R : Matrix (Fin n) (Fin k) ℝ := fun i j ↦ rays j i
  have hH_poly : is_polyhedron H := by
    -- Encode the nonnegativity constraints and the single cut inequality as one matrix system.
    refine ⟨k + 1,
      fun i j ↦ Fin.cases (-a j) (fun i' ↦ -(1 : Matrix (Fin k) (Fin k) ℝ) i' j) i,
      fun i ↦ Fin.cases (-1 : ℝ) (fun _ ↦ (0 : ℝ)) i, ?_⟩
    ext coeffs
    constructor
    · rintro ⟨hcoeffs_nonneg, hcut⟩
      intro i
      cases i using Fin.cases with
      | zero =>
          simpa [a, Matrix.mulVec, dotProduct] using (neg_le_neg hcut)
      | succ i =>
          simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using hcoeffs_nonneg i
    · intro hcoeffs
      constructor
      · intro j
        simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using hcoeffs j.succ
      · have hzero := hcoeffs 0
        have hzero' : -(a ⬝ᵥ coeffs) ≤ -1 := by
          simpa [a, Matrix.mulVec, dotProduct] using hzero
        linarith
  have hLinear_poly : is_polyhedron (R.mulVecLin '' H) :=
    linearImage_isPolyhedron_of_polyhedron R.mulVecLin H hH_poly
  have hTranslate_poly :
      is_polyhedron ((fun z : Fin n → ℝ ↦ xbar + z) '' (R.mulVecLin '' H)) :=
    translate_isPolyhedron xbar hLinear_poly
  have hrewrite :
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} =
        ((fun z : Fin n → ℝ ↦ xbar + z) '' (R.mulVecLin '' H)) := by
    ext x
    constructor
    · rintro ⟨coeffs, hcoeffs_nonneg, hcut, hcorner⟩
      refine ⟨R *ᵥ coeffs, ?_, ?_⟩
      · exact ⟨coeffs, ⟨hcoeffs_nonneg, by simpa [a] using hcut⟩, rfl⟩
      · calc
          xbar + R *ᵥ coeffs = corner_point xbar rays coeffs := by
            rw [corner_point_def, rayMatrix_mulVec_eq_raySum]
          _ = x := hcorner
    · rintro ⟨z, ⟨coeffs, hcoeffs, hz⟩, rfl⟩
      rcases hcoeffs with ⟨hcoeffs_nonneg, hcut⟩
      refine ⟨coeffs, hcoeffs_nonneg, by simpa [a] using hcut, ?_⟩
      calc
        corner_point xbar rays coeffs = xbar + R *ᵥ coeffs := by
          rw [corner_point_def, rayMatrix_mulVec_eq_raySum]
        _ = xbar + z := by simpa using congrArg (fun w ↦ xbar + w) hz
  rw [hrewrite]
  exact hTranslate_poly

/-- Helper for Exercise 6.6: every mixed-integer ambient corner point outside `interior C`
already satisfies the cut description. -/
lemma ambientCornerDiffInterior_subset_cutDescription
    (hpn : p ≤ n)
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (hC_lattice_free : Disjoint (interior C) (mixed_integer_prefix_lattice hpn)) :
    P(hpn, xbar, rays) \ interior C ⊆
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} := by
  intro x hx
  rcases hx with ⟨hxP, _hx_not_mem_interior⟩
  rcases (mem_ambient_corner_polyhedron_iff hpn xbar rays x).mp hxP with
    ⟨coeffs, hcoeffs_mem, hcorner⟩
  have hcoeffs_nonneg :
      ∀ j : Fin k, 0 ≤ coeffs j :=
    (mem_corner_polyhedron_iff hpn xbar rays coeffs).mp hcoeffs_mem |>.1
  refine ⟨coeffs, hcoeffs_nonneg, ?_, hcorner⟩
  exact intersection_cut_valid_for_corner_polyhedron
    hpn C xbar rays hC_closed hC_convex hxbar_mem hC_lattice_free hcoeffs_mem

theorem ch6_sec6_5_exercise_6_6
    (hpn : p ≤ n)
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hperiods : HasPositiveLatticePeriods hpn rays)
    (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (hC_lattice_free : Disjoint (interior C) (mixed_integer_prefix_lattice hpn)) :
    closedConvexHull ℝ (P(hpn, xbar, rays) \ interior C) ⊆
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} := by
  -- The mixed-integer corner satisfies the intersection cut.
  refine closedConvexHull_min
    (ambientCornerDiffInterior_subset_cutDescription
      hpn C xbar rays hC_closed hC_convex hxbar_mem hC_lattice_free)
    (convex_of_is_polyhedron (cutDescription_isPolyhedron C xbar rays))
    (isClosed_of_isPolyhedron (cutDescription_isPolyhedron C xbar rays))

/-- At a finite exit distance the ray is outside the open interior.
Otherwise an open interval would extend beyond the supremum. -/
lemma ray_exit {C : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r : Fin k → Fin n → ℝ}
    (j : Fin k) (ht : ray_intersection_parameter C x r j ≠ ⊤) :
    x + (ray_intersection_parameter C x r j).toReal • r j ∉ interior C := by
  let a := ray_intersection_parameter C x r j
  intro h
  have cont : Continuous (fun t : ℝ => x + t • r j) := by fun_prop
  have nh : {t : ℝ | x + t • r j ∈ interior C} ∈ nhds a.toReal :=
    cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h)
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp nh
  let t := a.toReal + ε/2
  have hi : x + t • r j ∈ interior C := sub (by
    rw [Metric.mem_ball,Real.dist_eq]
    simp [t,abs_of_pos (half_pos pos)]; linarith)
  have nn : 0 ≤ t := add_nonneg ENNReal.toReal_nonneg (by positivity)
  have ub : ENNReal.ofReal t ≤ a :=
    le_sSup (s := ENNReal.ofReal '' ray_admissible_parameters C x r j)
      ⟨t,⟨nn,interior_subset hi⟩,rfl⟩
  have bad := ENNReal.toReal_mono ht ub
  rw [ENNReal.toReal_ofReal nn] at bad
  change a.toReal + ε/2 ≤ a.toReal at bad
  linarith

/-- A functional bounded below on the deleted relaxation is nonnegative
on the rays of a nonempty rational corner. -/
lemma nonneg_on_rays (hp : p ≤ n) {C : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} {r : Fin k → Fin n → ℝ}
    (hs : HasPositiveLatticePeriods hp r)
    (hne : (corner_polyhedron hp x r).Nonempty)
    (free : Disjoint (interior C) (mixed_integer_prefix_lattice hp))
    (f : (Fin n → ℝ) →L[ℝ] ℝ) (u : ℝ)
    (lb : ∀ v ∈ basis_relaxation x r \ interior C, u < f v) (j : Fin k) :
    0 ≤ f (r j) := by
  obtain ⟨s,h⟩ := hne
  obtain ⟨t,ht,hl⟩ := hs j
  have hall (m : ℕ) : u < f (corner_point x r s) + (m : ℝ) * (t * f (r j)) := by
    let v := corner_point x r s + (m : ℝ) • (t • r j)
    have lat : v ∈ mixed_integer_prefix_lattice hp := by
      intro i
      obtain ⟨a,ha⟩ := h.2 i
      obtain ⟨b,hb⟩ := hl i
      refine ⟨a + (m : ℤ) * b,?_⟩
      change corner_point x r s (Fin.castLE hp i) + (m : ℝ) * ((t • r j) (Fin.castLE hp i)) = _
      rw [ha,hb]
      push_cast
      ring
    have mem : v ∈ basis_relaxation x r := by
      refine ⟨s + ((m : ℝ) * t) • Pi.single j 1,?_,?_⟩
      · intro i
        by_cases e : i = j
        · subst i; simpa using add_nonneg (h.1 j) (mul_nonneg (Nat.cast_nonneg m) ht.le)
        · simpa [Pi.single_apply,e] using h.1 i
      · simp only [v,corner_point_def,Pi.add_apply,add_smul,Finset.sum_add_distrib]
        rw [Finset.sum_eq_single j (f := fun i =>
          (((m : ℝ) * t) • (Pi.single j 1 : Fin k → ℝ)) i • r i)]
        · simp [mul_smul,add_assoc]
        · intro i _ e; simp [Pi.single_apply,e]
        · simp
    have b := lb v ⟨mem,fun hv => Set.disjoint_left.mp free hv lat⟩
    simpa [v] using b
  by_contra! neg
  have pos := mul_pos ht (neg_pos.mpr neg)
  obtain ⟨m,hm⟩ := exists_nat_gt ((f (corner_point x r s) - u) / (t * -f (r j)))
  have := (div_lt_iff₀ pos).mp hm
  linarith [hall m]

/-- Section 6.2 uses P(B), the continuous relaxation from p. 249, with
the rational rays of a nonempty corner. This equality concerns that P(B). -/
theorem exercise_6_6 (hp : p ≤ n) (C : Set (Fin n → ℝ)) (x : Fin n → ℝ)
    (r : Fin k → Fin n → ℝ) (hs : HasPositiveLatticePeriods hp r)
    (hne : (corner_polyhedron hp x r).Nonempty)
    (hc : Convex ℝ C) (hx : x ∈ interior C)
    (free : Disjoint (interior C) (mixed_integer_prefix_lattice hp)) :
    closedConvexHull ℝ (basis_relaxation x r \ interior C) =
      {v | ∃ s : Fin k → ℝ, (∀ j, 0 ≤ s j) ∧
        1 ≤ intersection_cut_coeff C x r ⬝ᵥ s ∧ corner_point x r s = v} := by
  apply Set.Subset.antisymm
  · exact closedConvexHull_min (basisRelaxationDiffInterior_subset_cutDescription C x r hc hx)
      (convex_of_is_polyhedron (cutDescription_isPolyhedron C x r))
      (isClosed_of_isPolyhedron (cutDescription_isPolyhedron C x r))
  rintro _ ⟨s,nn,cut,rfl⟩
  by_contra h
  obtain ⟨f,u,lt,sep⟩ := geometric_hahn_banach_point_closed convex_closedConvexHull
    isClosed_closedConvexHull h
  have lb : ∀ v ∈ basis_relaxation x r \ interior C, u < f v :=
    fun v hv => sep v (subset_closedConvexHull hv)
  have pos := nonneg_on_rays hp hs hne free f u lb
  simp only [corner_point_def,map_add,map_sum,map_smul,smul_eq_mul] at lt
  have gap : 0 < u - f x := by
    have hsum : 0 ≤ ∑ i, s i * f (r i) := Finset.sum_nonneg fun i _ => mul_nonneg (nn i) (pos i)
    linarith
  have coeff (j) : (u - f x) * intersection_cut_coeff C x r j ≤ f (r j) := by
    rw [intersection_cut_coeff_eq_inv_ray_intersection_parameter]
    let a := ray_intersection_parameter C x r j
    by_cases ht : a = ⊤
    · change _ * a.toReal⁻¹ ≤ _
      simpa [ht] using pos j
    have ha : 0 < a.toReal :=
      ENNReal.toReal_pos_iff.mpr ⟨ray_intersection_parameter_pos_of_mem_interior x r hx j,
        lt_top_iff_ne_top.mpr ht⟩
    have hr : x + a.toReal • r j ∈ basis_relaxation x r := by
      refine ⟨a.toReal • Pi.single j 1,?_,cornerPoint_smul_single x r j _⟩
      intro i
      by_cases e : i = j <;> simp [Pi.single_apply,e,ha.le]
    have h := lb _ ⟨hr,ray_exit j ht⟩
    rw [map_add,map_smul,smul_eq_mul] at h
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ ha).mpr (by linarith)
  have hsum : (u - f x) * (intersection_cut_coeff C x r ⬝ᵥ s) ≤ ∑ i, s i * f (r i) := by
    rw [dotProduct,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc,mul_comm (s i)]
    exact mul_le_mul_of_nonneg_right (coeff i) (nn i)
  linarith [mul_le_mul_of_nonneg_left cut gap.le]

end IntersectionCut

namespace IntersectionCut
namespace EmptyCorner
noncomputable section
def apex : Fin 3 → ℝ := ![1/2,0,0]
def rays : Fin 2 → Fin 3 → ℝ := ![![0,1,0],![0,0,1]]
def slab : Set (Fin 3 → ℝ) := {x | 1/4 ≤ x 0 ∧ x 0 ≤ 3/4 ∧ x 1 - x 2 ≤ 1}

lemma core {v : Fin 3 → ℝ} (h : 1/4 < v 0 ∧ v 0 < 3/4 ∧ v 1 - v 2 < 1) :
    v ∈ interior slab := by
  refine interior_maximal (show {x : Fin 3 → ℝ | 1/4 < x 0 ∧ x 0 < 3/4 ∧ x 1 - x 2 < 1} ⊆ slab from ?_) ?_ h
  · exact fun _ a => ⟨a.1.le,a.2.1.le,a.2.2.le⟩
  · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt ((continuous_apply 1).sub (continuous_apply 2)) continuous_const))

lemma coords (s : Fin 2 → ℝ) :
    corner_point apex rays s 0 = 1/2 ∧ corner_point apex rays s 1 = s 0 ∧
    corner_point apex rays s 2 = s 1 := by
  simp [corner_point_def,Fin.sum_univ_two,apex,rays]

/-- A rational cone parallel to a lattice-free strip need not satisfy the equality
if its mixed-integer corner is empty. -/
theorem exercise_6_6_empty_corner_counterexample :
    HasPositiveLatticePeriods (by decide : 1 ≤ 3) rays ∧
    ¬ (corner_polyhedron (by decide : 1 ≤ 3) apex rays).Nonempty ∧
    IsClosed slab ∧ Convex ℝ slab ∧ apex ∈ interior slab ∧
    Disjoint (interior slab) (mixed_integer_prefix_lattice (by decide : 1 ≤ 3)) ∧
    closedConvexHull ℝ (basis_relaxation apex rays \ interior slab) ≠
      {v | ∃ s : Fin 2 → ℝ, (∀ j, 0 ≤ s j) ∧
        1 ≤ intersection_cut_coeff slab apex rays ⬝ᵥ s ∧ corner_point apex rays s = v} := by
  have cv : Convex ℝ slab := by
    intro x hx y hy a b ha hb hab
    unfold slab at *
    simp only [Set.mem_setOf_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
    obtain ⟨h1,h2,h3⟩ := hx
    obtain ⟨h4,h5,h6⟩ := hy
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  have ap : apex ∈ interior slab := core (by change (1:ℝ)/4 < 1/2 ∧ (1:ℝ)/2 < 3/4 ∧ (0:ℝ)-0 < 1; norm_num)
  have free : Disjoint (interior slab) (mixed_integer_prefix_lattice (by decide : 1 ≤ 3)) := by
    refine Set.disjoint_left.mpr ?_
    intro v hv h
    obtain ⟨z,hz⟩ := h 0
    change v 0 = (z : ℝ) at hz
    obtain ⟨a,b,_⟩ := interior_subset hv
    have l : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
    have r : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
    omega
  refine ⟨?_,?_,?_,cv,ap,free,?_⟩
  · intro j
    refine ⟨1,one_pos,fun i => ⟨0,?_⟩⟩
    fin_cases i <;> fin_cases j <;> norm_num [rays,Fin.castLE]
  · rintro ⟨s,_,h⟩
    exact Set.disjoint_left.mp free (core (v := apex) (by change (1:ℝ)/4 < 1/2 ∧ (1:ℝ)/2 < 3/4 ∧ (0:ℝ)-0 < 1; norm_num))
      (fun i => by
        obtain ⟨z,hz⟩ := h i
        refine ⟨z,?_⟩
        fin_cases i
        exact (coords s).1.symm.trans hz)
  · exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le (continuous_apply 0) continuous_const).inter
        (isClosed_le ((continuous_apply 1).sub (continuous_apply 2)) continuous_const))
  let H := {x : Fin 3 → ℝ | 1 ≤ x 1 - x 2}
  have sub : closedConvexHull ℝ (basis_relaxation apex rays \ interior slab) ⊆ H := by
    apply closedConvexHull_min
    · rintro _ ⟨⟨s,_,rfl⟩,out⟩
      change 1 ≤ corner_point apex rays s 1 - corner_point apex rays s 2
      apply le_of_not_gt
      exact fun bad => out (core ⟨by rw [(coords s).1]; norm_num,
        by rw [(coords s).1]; norm_num,bad⟩)
    · intro x hx y hy a b ha hb hab
      change 1 ≤ x 1 - x 2 at hx
      change 1 ≤ y 1 - y 2 at hy
      simp only [H,Set.mem_setOf_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      nlinarith
    · exact isClosed_le continuous_const ((continuous_apply 1).sub (continuous_apply 2))
  have cut := basisRelaxationPoint_mem_cutRegion_of_not_mem_interior slab apex rays cv ap
    (coeffs := ![2,0]) (by intro j; fin_cases j <;> norm_num) (by
      intro h
      have bad := (interior_subset h).2.2
      rw [(coords _).2.1,(coords _).2.2] at bad
      norm_num at bad)
  have nn : 0 ≤ intersection_cut_coeff slab apex rays 1 := by
    rw [intersection_cut_coeff_eq_inv_ray_intersection_parameter]
    exact inv_nonneg.mpr ENNReal.toReal_nonneg
  intro e
  rw [e] at sub
  have bad := sub (show corner_point apex rays ![2,2] ∈ _ from
    ⟨![2,2],by intro j; fin_cases j <;> norm_num,by
      simp [dotProduct,Fin.sum_univ_two] at cut ⊢
      linarith,rfl⟩)
  simp only [H,Set.mem_setOf_eq,(coords _).2.1,(coords _).2.2] at bad
  norm_num at bad

end
end EmptyCorner
end IntersectionCut

namespace IntersectionCut
/-- Rational tableau rays have the required period by clearing denominators. -/
lemma rational_periods {n p k : ℕ} (hp : p ≤ n) (r : Fin k → Fin n → ℚ) :
    HasPositiveLatticePeriods hp (fun j i => (r j i : ℝ)) := by
  intro j
  let D := ∏ i, (r j i).den
  have hd : 0 < D := Finset.prod_pos fun i _ => (r j i).den_pos
  refine ⟨D,by exact_mod_cast hd,?_⟩
  intro i
  let q := r j (Fin.castLE hp i)
  have dvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun a => (r j a).den) (Finset.mem_univ _)
  obtain ⟨b,hb⟩ := dvd
  refine ⟨(b : ℤ) * q.num,?_⟩
  change (D : ℝ) * (q : ℝ) = _
  have ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hb,Rat.cast_def]
  push_cast
  field_simp

theorem exercise_6_6_rational {n p k : ℕ} (hp : p ≤ n)
    (C : Set (Fin n → ℝ)) (x : Fin n → ℝ) (r : Fin k → Fin n → ℚ)
    (hne : (corner_polyhedron hp x (fun j i => (r j i : ℝ))).Nonempty)
    (hc : Convex ℝ C) (hx : x ∈ interior C)
    (free : Disjoint (interior C) (mixed_integer_prefix_lattice hp)) :
    let rays := fun j i => (r j i : ℝ)
    closedConvexHull ℝ (basis_relaxation x rays \ interior C) =
      {v | ∃ s : Fin k → ℝ, (∀ j, 0 ≤ s j) ∧
        1 ≤ intersection_cut_coeff C x rays ⬝ᵥ s ∧ corner_point x rays s = v} :=
  exercise_6_6 hp C x _ (rational_periods hp r) hne hc hx free
end IntersectionCut
