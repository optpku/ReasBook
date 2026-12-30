/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_4.ch1_sec1_4_theorem_1_5
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_8.ch4_sec4_8_theorem_4_30
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_8_2.ch4_sec4_8_2_lemma_4_35
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_11.ch3_sec3_11_definition_3_11_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_definition_3_18_extra_1

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_10.ch3_sec3_10_definition_3_10_extra_3

section Lemma438

variable {m n p : ℕ}

open scoped BigOperators Matrix

/-- the flattened recession
system consists of the original homogeneous rows followed by the nonnegativity rows. -/
private def nonnegativeMixedRecessionMatrix
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ) :
    Matrix (Fin (m + (n + p))) (Fin (n + p)) ℚ :=
  fun i ↦ Fin.addCases
    (fun k ↦ Fin.append (A k) (G k))
    (fun k j ↦ if j = k then -1 else 0)
    i

/-- membership in the flattened
homogeneous nonnegative mixed system is exactly the expected blockwise condition. -/
private lemma mem_nonnegativeMixedRecessionPolyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {u : Fin (n + p) → ℝ} :
    u ∈ rational_matrix_polyhedron (nonnegativeMixedRecessionMatrix A G) 0 ↔
      (A.map (Rat.castHom ℝ)).mulVec (fun i ↦ u (Fin.castAdd p i)) +
          (G.map (Rat.castHom ℝ)).mulVec (fun j ↦ u (Fin.natAdd n j)) ≤ 0 ∧
        (0 ≤ fun i ↦ u (Fin.castAdd p i)) ∧
        (0 ≤ fun j ↦ u (Fin.natAdd n j)) := by
  -- Split the augmented rows into the original homogeneous system and `-uᵢ ≤ 0`.
  rw [mem_rational_matrix_polyhedron]
  constructor
  · intro hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hi := hu (Fin.castAdd (n + p) i)
      simpa [nonnegativeMixedRecessionMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_add, Fin.appendEquiv] using hi
    · intro i
      have hi := hu (Fin.natAdd m (Fin.castAdd p i))
      have hsum :
          ∑ j : Fin (n + p),
              (((if j = Fin.castAdd p i then (-1 : ℚ) else 0 : ℚ) : ℝ) * u j) =
            -u (Fin.castAdd p i) := by
        rw [Finset.sum_eq_single (Fin.castAdd p i)]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      have hnonpos : -u (Fin.castAdd p i) ≤ 0 := by
        simpa [nonnegativeMixedRecessionMatrix, Matrix.mulVec, dotProduct, hsum] using hi
      exact neg_nonpos.mp hnonpos
    · intro i
      have hi := hu (Fin.natAdd m (Fin.natAdd n i))
      have hsum :
          ∑ j : Fin (n + p),
              (((if j = Fin.natAdd n i then (-1 : ℚ) else 0 : ℚ) : ℝ) * u j) =
            -u (Fin.natAdd n i) := by
        rw [Finset.sum_eq_single (Fin.natAdd n i)]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      have hnonpos : -u (Fin.natAdd n i) ≤ 0 := by
        simpa [nonnegativeMixedRecessionMatrix, Matrix.mulVec, dotProduct, hsum] using hi
      exact neg_nonpos.mp hnonpos
  · rintro ⟨hsystem, hx, hy⟩ row
    refine Fin.addCases ?_ ?_ row
    · intro i
      simpa [nonnegativeMixedRecessionMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_add, Fin.appendEquiv] using hsystem i
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro i
        have hsum :
            ∑ j : Fin (n + p),
                (((if j = Fin.castAdd p i then (-1 : ℚ) else 0 : ℚ) : ℝ) * u j) =
              -u (Fin.castAdd p i) := by
          rw [Finset.sum_eq_single (Fin.castAdd p i)]
          · simp
          · intro j _ hj
            simp [hj]
          · simp
        simpa [nonnegativeMixedRecessionMatrix, Matrix.mulVec, dotProduct, hsum] using
          (neg_nonpos.mpr (hx i))
      · intro i
        have hsum :
            ∑ j : Fin (n + p),
                (((if j = Fin.natAdd n i then (-1 : ℚ) else 0 : ℚ) : ℝ) * u j) =
              -u (Fin.natAdd n i) := by
          rw [Finset.sum_eq_single (Fin.natAdd n i)]
          · simp
          · intro j _ hj
            simp [hj]
          · simp
        simpa [nonnegativeMixedRecessionMatrix, Matrix.mulVec, dotProduct, hsum] using
          (neg_nonpos.mpr (hy i))

/-- the augmented homogeneous
matrix preserves the input entry bound up to the fixed encoding cost of `0` and `-1`. -/
private lemma nonnegativeMixedRecessionMatrix_encoding_le
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {L : ℕ}
    (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
    (hG : ∀ i j, EncodingSize.rational (G i j) ≤ L) :
    ∀ i j, EncodingSize.rational (nonnegativeMixedRecessionMatrix A G i j) ≤ L + 3 := by
  -- Original rows use the given bound; added rows contain only `0` and `-1`.
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro k
    refine Fin.addCases ?_ ?_ j
    · intro l
      simpa [nonnegativeMixedRecessionMatrix] using
        (hA k l).trans (Nat.le_add_right L 3)
    · intro l
      simpa [nonnegativeMixedRecessionMatrix] using
        (hG k l).trans (Nat.le_add_right L 3)
  · intro k
    by_cases hjk : j = k
    · simp [nonnegativeMixedRecessionMatrix, hjk, EncodingSize.rational_eq]
    · simp [nonnegativeMixedRecessionMatrix, hjk, EncodingSize.rational_eq]

/-- casting an integer vector to
`ℚ` increases its encoding size by exactly one bit per coordinate. -/
private lemma rationalVector_intCast_encoding_eq (x : Fin n → ℤ) :
    EncodingSize.rationalVector (fun i ↦ (x i : ℚ)) =
      EncodingSize.integerVector x + n := by
  -- Expand both vector encodings and compare the corresponding coordinates.
  simp [EncodingSize.rationalVector_eq_sum, EncodingSize.integerVector_eq_sum,
    EncodingSize.rational_eq, EncodingSize.integer_eq, Rat.num_intCast, Rat.den_intCast,
    Nat.size_one, Finset.sum_add_distrib]

/-- the nonnegative
mixed-integer hull remains in the product nonnegative orthant. -/
private lemma nonnegativeMixedIntegerHull_nonnegative
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    {xy : MixedRealPoint n p}
    (hxy : xy ∈ convexHull ℝ (nonnegative_rational_mixed_integer_points A G b)) :
    0 ≤ xy.1 ∧ 0 ≤ xy.2 := by
  -- The product orthant is convex and contains every feasible generator of the hull.
  have hsubset :
      nonnegative_rational_mixed_integer_points A G b ⊆
        {uv : MixedRealPoint n p | 0 ≤ uv.1 ∧ 0 ≤ uv.2} := by
    intro uv huv
    have huvPoly := (mem_mixed_integer_points_iff.mp huv).1
    exact ⟨huvPoly.2.1, huvPoly.2.2⟩
  have hconvex : Convex ℝ {uv : MixedRealPoint n p | 0 ≤ uv.1 ∧ 0 ≤ uv.2} := by
    intro u hu v hv a c ha hc hac
    constructor
    · intro i
      exact add_nonneg (smul_nonneg ha (hu.1 i)) (smul_nonneg hc (hv.1 i))
    · intro j
      exact add_nonneg (smul_nonneg ha (hu.2 j)) (smul_nonneg hc (hv.2 j))
  exact convexHull_min hsubset hconvex hxy

/-- a nonempty subset of the
product nonnegative orthant is pointed. -/
private lemma isPointed_of_nonempty_subset_mixedNonnegative
    {P : Set (MixedRealPoint n p)}
    (hP_nonempty : P.Nonempty)
    (hP_nonnegative : ∀ xy ∈ P, 0 ≤ xy.1 ∧ 0 ≤ xy.2) :
    is_pointed P := by
  -- A lineality direction can be translated by every real scalar from one fixed point of `P`.
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro r hr
  rcases hP_nonempty with ⟨u, hu⟩
  apply Prod.ext
  · funext i
    by_contra hri
    have hri' : r.1 i ≠ 0 := by simpa using hri
    have htranslated :=
      (mem_linealitySpace_iff.mp hr) hu (-((u.1 i + 1) / r.1 i))
    have hnonnegative := (hP_nonnegative _ htranslated).1 i
    -- This scalar makes the selected first-block coordinate equal to `-1`.
    have hcoord :
        (u + (-((u.1 i + 1) / r.1 i)) • r).1 i = -1 := by
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hri']
      ring
    rw [hcoord] at hnonnegative
    norm_num at hnonnegative

  · funext j
    by_contra hrj
    have hrj' : r.2 j ≠ 0 := by simpa using hrj
    have htranslated :=
      (mem_linealitySpace_iff.mp hr) hu (-((u.2 j + 1) / r.2 j))
    have hnonnegative := (hP_nonnegative _ htranslated).2 j
    -- The same translation argument handles every second-block coordinate.
    have hcoord :
        (u + (-((u.2 j + 1) / r.2 j)) • r).2 j = -1 := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hrj']
      ring
    rw [hcoord] at hnonnegative
    norm_num at hnonnegative

/-- the recession cone of a
nonempty nonnegative mixed system is its homogeneous nonnegative system. -/
private lemma mem_recessionCone_nonnegativeRationalMixedPolyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    (hP : (nonnegative_rational_mixed_polyhedron A G b).Nonempty)
    {r : MixedRealPoint n p} :
    r ∈ recessionCone (nonnegative_rational_mixed_polyhedron A G b) ↔
      (A.map (Rat.castHom ℝ)).mulVec r.1 + (G.map (Rat.castHom ℝ)).mulVec r.2 ≤ 0 ∧
        0 ≤ r.1 ∧ 0 ≤ r.2 := by
  rw [mem_recessionCone_iff]
  constructor
  · intro hr
    rcases hP with ⟨xy, hxy⟩
    have hxySpec := mem_nonnegative_rational_mixed_polyhedron_iff.mp hxy
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_contra hi
      have hiPos :
          0 < ((A.map (Rat.castHom ℝ)).mulVec r.1 +
            (G.map (Rat.castHom ℝ)).mulVec r.2) i := lt_of_not_ge hi
      let t : ℝ :=
        ((b i : ℝ) -
            ((A.map (Rat.castHom ℝ)).mulVec xy.1 +
              (G.map (Rat.castHom ℝ)).mulVec xy.2) i + 1) /
          ((A.map (Rat.castHom ℝ)).mulVec r.1 +
            (G.map (Rat.castHom ℝ)).mulVec r.2) i
      have ht : 0 ≤ t := by
        dsimp [t]
        refine div_nonneg ?_ hiPos.le
        exact add_nonneg (sub_nonneg.mpr (hxySpec.1 i)) zero_le_one
      have htranslated :=
        mem_nonnegative_rational_mixed_polyhedron_iff.mp (hr hxy t ht)
      have hrow := htranslated.1 i
      have htMul :
          t * ((A.map (Rat.castHom ℝ)).mulVec r.1 +
            (G.map (Rat.castHom ℝ)).mulVec r.2) i =
          (b i : ℝ) -
            ((A.map (Rat.castHom ℝ)).mulVec xy.1 +
              (G.map (Rat.castHom ℝ)).mulVec xy.2) i + 1 := by
        dsimp [t]
        exact div_mul_cancel₀ _ hiPos.ne'
      have hrow' :
          ((A.map (Rat.castHom ℝ)).mulVec xy.1 +
              (G.map (Rat.castHom ℝ)).mulVec xy.2) i +
            t * ((A.map (Rat.castHom ℝ)).mulVec r.1 +
              (G.map (Rat.castHom ℝ)).mulVec r.2) i ≤ (b i : ℝ) := by
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul, mul_add,
          add_assoc, add_left_comm, add_comm] using hrow
      linarith
    · intro i
      by_contra hi
      have hri : r.1 i < 0 := lt_of_not_ge hi
      let t : ℝ := (xy.1 i + 1) / (-r.1 i)
      have ht : 0 ≤ t := div_nonneg (add_nonneg (hxySpec.2.1 i) zero_le_one) (neg_nonneg.mpr hri.le)
      have htranslated :=
        (mem_nonnegative_rational_mixed_polyhedron_iff.mp (hr hxy t ht)).2.1 i
      have hcoord : (xy + t • r).1 i = -1 := by
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [t]
        field_simp [hri.ne]
        ring
      rw [hcoord] at htranslated
      norm_num at htranslated
    · intro j
      by_contra hj
      have hrj : r.2 j < 0 := lt_of_not_ge hj
      let t : ℝ := (xy.2 j + 1) / (-r.2 j)
      have ht : 0 ≤ t := div_nonneg (add_nonneg (hxySpec.2.2 j) zero_le_one) (neg_nonneg.mpr hrj.le)
      have htranslated :=
        (mem_nonnegative_rational_mixed_polyhedron_iff.mp (hr hxy t ht)).2.2 j
      have hcoord : (xy + t • r).2 j = -1 := by
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [t]
        field_simp [hrj.ne]
        ring
      rw [hcoord] at htranslated
      norm_num at htranslated
  · rintro ⟨hrSystem, hrx, hry⟩ xy hxy t ht
    have hxySpec := mem_nonnegative_rational_mixed_polyhedron_iff.mp hxy
    rw [mem_nonnegative_rational_mixed_polyhedron_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hscaled :
          t * ((A.map (Rat.castHom ℝ)).mulVec r.1 +
            (G.map (Rat.castHom ℝ)).mulVec r.2) i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht (hrSystem i)
      have hsum :
          ((A.map (Rat.castHom ℝ)).mulVec xy.1 +
              (G.map (Rat.castHom ℝ)).mulVec xy.2) i +
            t * ((A.map (Rat.castHom ℝ)).mulVec r.1 +
              (G.map (Rat.castHom ℝ)).mulVec r.2) i ≤ (b i : ℝ) := by
        linarith [hxySpec.1 i]
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul, mul_add,
        add_assoc, add_left_comm, add_comm] using hsum
    · intro i
      exact add_nonneg (hxySpec.2.1 i) (mul_nonneg ht (hrx i))
    · intro j
      exact add_nonneg (hxySpec.2.2 j) (mul_nonneg ht (hry j))

/-- extreme recession rays of the
flattened mixed-integer hull have uniformly bounded positive rational rescalings. -/
private theorem flattenedNonnegativeMixedHullExtremeRays_havePolynomiallyBoundedEncoding :
    ∃ πr : Polynomial ℕ,
      ∀ {m n p : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (G : Matrix (Fin m) (Fin p) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
        (hG : ∀ i j, EncodingSize.rational (G i j) ≤ L)
        (hS : (nonnegative_rational_mixed_integer_points A G b).Nonempty)
        (r : Fin (n + p) → ℝ),
        IsExtremeRayOfPolyhedron
            (Fin.appendEquiv n p ''
              convexHull ℝ (nonnegative_rational_mixed_integer_points A G b)) r →
          ∃ t : ℝ, 0 < t ∧ ∃ rq : Fin (n + p) → ℚ,
            (fun k ↦ (rq k : ℝ)) = t • r ∧
              EncodingSize.rationalVector rq ≤ πr.eval (n + p + L + 3) := by
  obtain ⟨πr, hπr⟩ := rational_extreme_rays_have_polynomially_bounded_rescaled_encoding_size
  refine ⟨πr, ?_⟩
  intro m n p A G b L hA hG hS r hr
  let Q := nonnegative_rational_mixed_polyhedron A G b
  let H := convexHull ℝ (nonnegative_rational_mixed_integer_points A G b)
  have hQNonempty : Q.Nonempty := by
    rcases hS with ⟨xy, hxy⟩
    exact ⟨xy, (mem_mixed_integer_points_iff.mp hxy).1⟩
  have hQrat : is_rational_mixed_polyhedron Q := by
    exact nonnegative_rational_mixed_polyhedron_is_rational_mixed_polyhedron A G b
  have hrecMixed : recessionCone H = recessionCone Q := by
    simpa [H, Q, nonnegative_rational_mixed_integer_points] using
      mixed_integer_hull_recessionCone_eq Q hQrat hS
  have hrecFlat :
      recessionCone (Fin.appendEquiv n p '' H) =
        rational_matrix_polyhedron (nonnegativeMixedRecessionMatrix A G) 0 := by
    ext u
    let d : MixedRealPoint n p := (Fin.appendEquiv n p).symm u
    have hud : Fin.appendEquiv n p d = u := (Fin.appendEquiv n p).apply_symm_apply u
    rw [← hud, mem_recessionCone_flatten_iff, hrecMixed,
      mem_recessionCone_nonnegativeRationalMixedPolyhedron_iff hQNonempty]
    simpa [Fin.appendEquiv] using
      (mem_nonnegativeMixedRecessionPolyhedron_iff (A := A) (G := G)
        (u := Fin.appendEquiv n p d)).symm
  have hr' :
      IsExtremeRayOfPolyhedron
        (rational_matrix_polyhedron (nonnegativeMixedRecessionMatrix A G) 0) r := by
    change IsExtremeRayOfCone
      (recessionCone (rational_matrix_polyhedron (nonnegativeMixedRecessionMatrix A G) 0)) r
    let D := (nonnegativeMixedRecessionMatrix A G).map (Rat.castHom ℝ)
    have he : recessionCone (rational_matrix_polyhedron (nonnegativeMixedRecessionMatrix A G) 0) =
        rational_matrix_polyhedron (nonnegativeMixedRecessionMatrix A G) 0 := by
      have hd : rational_matrix_polyhedron (nonnegativeMixedRecessionMatrix A G) 0 =
          polyhedron_le_set D 0 := by simp [rational_matrix_polyhedron,D,polyhedron_le_set]; rfl
      rw [hd, polyhedron_recessionCone_eq_homogeneous_solution_set D 0 ⟨0, by intro i; simp⟩]
      rfl
    rw [he, ← hrecFlat]
    exact (isExtremeRayOfPolyhedron_iff.mp hr)
  have hzero :
      ∀ i : Fin (m + (n + p)), EncodingSize.rational ((0 : Fin (m + (n + p)) → ℚ) i) ≤ L + 3 := by
    intro i
    simp [EncodingSize.rational_eq]
  obtain ⟨t, ht, rq, hrq, hsize⟩ :=
    hπr (nonnegativeMixedRecessionMatrix A G) (fun _ ↦ 0) (L + 3)
      (nonnegativeMixedRecessionMatrix_encoding_le hA hG) hzero r hr'
  refine ⟨t, ht, rq, hrq, ?_⟩
  simpa [Nat.add_assoc] using hsize


/-- Preserve precisely the active rows. Strict rows can all be normalized to slack
at least one. Fixing an orthant makes the auxiliary system pointed. -/
private lemma smallSigns438 :
    ∃ π : Polynomial ℕ, ∀ {k d : ℕ} (B : ℕ) (r : Fin k → Fin d → ℚ)
      (u : Fin d → ℝ), (∀ i j, EncodingSize.rational (r i j) ≤ B) →
      (∀ i, (fun j => (r i j : ℝ)) ⬝ᵥ u ≤ 0) →
      ∃ q : Fin d → ℚ, EncodingSize.rationalVector q ≤ π.eval (d + (B+3)) ∧
        ∀ i, (fun j => (r i j : ℝ)) ⬝ᵥ (fun j => (q j : ℝ)) ≤ 0 ∧
          ((fun j => (r i j : ℝ)) ⬝ᵥ (fun j => (q j : ℝ)) = 0 ↔
            (fun j => (r i j : ℝ)) ⬝ᵥ u = 0) := by
  classical
  obtain ⟨π, hπ⟩ := rational_vertices_have_polynomially_bounded_encoding_size
  refine ⟨π, ?_⟩
  intro k d B r u hr hu
  let s (i : Fin k) := (fun j => (r i j : ℝ)) ⬝ᵥ u
  let I := (Fin k ⊕ Fin k) ⊕ Fin d
  let e := Fintype.equivFin I
  let row : I → Fin d → ℚ := Sum.elim
    (Sum.elim r (fun i j => if s i = 0 then -r i j else 0))
    (fun l j => if j = l then (if u l ≥ 0 then -1 else 1) else 0)
  let rhs : I → ℚ := Sum.elim (Sum.elim (fun i => if s i = 0 then 0 else -1)
    (fun _ => 0)) (fun _ => 0)
  let A : Matrix (Fin (Fintype.card I)) (Fin d) ℚ := fun a => row (e.symm a)
  let b := fun a => rhs (e.symm a)
  let D := A.map (Rat.castHom ℝ)
  let c := fun a => (b a : ℝ)
  let P := polyhedron_le_set D c
  have eq (i : I) (x : Fin d → ℝ) :
      (D *ᵥ x) (e i) = (fun j => (row i j : ℝ)) ⬝ᵥ x := by
    simp [D,A,Matrix.mulVec]
  let t := ∑ i, (-s i)⁻¹
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (neg_nonneg.mpr (hu i))
  have hne : P.Nonempty := by
    refine ⟨t • u, ?_⟩
    intro a
    obtain ⟨l, rfl⟩ := e.surjective a
    change (D *ᵥ (t • u)) (e l) ≤ c (e l)
    rw [eq, dotProduct_smul, smul_eq_mul]
    simp only [c,b,Equiv.symm_apply_apply]
    rcases l with (i|i)|l
    · change t * s i ≤ ((if s i = 0 then 0 else -1 : ℚ) : ℝ)
      by_cases hi : s i = 0
      · simp [hi]
      have hs : 0 < -s i := neg_pos.mpr (lt_of_le_of_ne (hu i) hi)
      have h : (-s i)⁻¹ ≤ t :=
        Finset.single_le_sum (f := fun j => (-s j)⁻¹)
          (fun j _ => inv_nonneg.mpr (neg_nonneg.mpr (hu j))) (Finset.mem_univ i)
      simp [hi]
      nlinarith [(inv_le_iff_one_le_mul₀ hs).mp h]
    · by_cases hi : s i = 0
      · simp [row,rhs,hi,dotProduct,neg_mul]
        <;> simp [s,dotProduct] at hi <;> simp [hi]
      · simp [row,rhs,hi]
    · by_cases hl : u l ≥ 0
      · simpa [row,rhs,hl,dotProduct,apply_ite Rat.cast,ite_mul] using mul_nonneg ht hl
      · simpa [row,rhs,hl,dotProduct,apply_ite Rat.cast,ite_mul] using mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hl)
  have hpt : is_pointed P := by
    rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
    intro x hx
    rw [show P = polyhedron_le_set D c from rfl, polyhedron_linealitySpace_eq_kernel_set D c hne] at hx
    change D *ᵥ x = 0 at hx
    funext l
    have h := eq (.inr l) x
    rw [hx] at h
    by_cases hl : u l ≥ 0 <;> simpa [row,hl,dotProduct,apply_ite Rat.cast,ite_mul,eq_comm] using h
  obtain ⟨x,hx⟩ := (polyhedron_extremePoints_nonempty_iff_is_pointed
    (show is_polyhedron P from ⟨_,D,c,rfl⟩) hne).mpr hpt
  have ha : ∀ a j, EncodingSize.rational (A a j) ≤ B+3 := by
    intro a j
    change EncodingSize.rational (row (e.symm a) j) ≤ B+3
    rcases e.symm a with (i|i)|l
    · exact (hr i j).trans (Nat.le_add_right ..)
    · by_cases hi : s i = 0
      · simpa [row, hi, EncodingSize.rational_eq] using (hr i j).trans (Nat.le_add_right B 3)
      · simp [row,hi,EncodingSize.rational_eq]
    · by_cases hj : j = l <;> by_cases hl : u l ≥ 0 <;> simp [row,hj,hl,EncodingSize.rational_eq]
  have hb : ∀ a, EncodingSize.rational (b a) ≤ B+3 := by
    intro a
    change EncodingSize.rational (rhs (e.symm a)) ≤ B+3
    rcases e.symm a with (i|i)|l
    · by_cases hi : s i = 0 <;> simp [rhs,hi,EncodingSize.rational_eq]
    all_goals simp [rhs,EncodingSize.rational_eq]
  obtain ⟨q,hq,hs⟩ := hπ A b (B+3) ha hb x hx
  refine ⟨q,hs,?_⟩
  intro i
  have hmem : D *ᵥ x ≤ c := (mem_extremePoints_iff_left.mp hx).1
  have h := hmem (e (.inl (.inl i)))
  have g := hmem (e (.inl (.inr i)))
  rw [eq,hq] at h g
  by_cases hi : s i = 0
  · simp [c,b,rhs,row,hi,dotProduct,neg_mul] at h g
    exact ⟨h,iff_of_true (le_antisymm h g) hi⟩
  · simp [c,b,rhs,row,hi] at h
    exact ⟨by linarith,iff_of_false (by linarith) hi⟩


private lemma snocSize438 {d B : ℕ} {v : Fin d → ℚ} {a : ℚ}
    (hv : EncodingSize.rationalVector v ≤ B) (ha : EncodingSize.rational a ≤ B) :
    ∀ j, EncodingSize.rational ((Fin.snoc v a : Fin (d+1) → ℚ) j) ≤ B := by
  intro j
  cases j using Fin.lastCases with
  | last => simpa using ha
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact le_trans (Finset.single_le_sum (f := fun j => EncodingSize.rational (v j))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hv

/-- The height-one slice inherits the same zero set because a sum of
nonpositive terms vanishes exactly when each summand vanishes. -/
private lemma boundedExposure438 :
    ∃ π : Polynomial ℕ, ∀ {d : ℕ} (Q : Set (Fin d → ℝ)), is_polyhedron Q →
      Q.Nonempty → is_pointed Q → ∀ B : ℕ, 3 ≤ B →
      (∀ x ∈ Q.extremePoints ℝ, ∃ v : Fin d → ℚ, x = (fun i => (v i : ℝ)) ∧
        EncodingSize.rationalVector v ≤ B) →
      (∀ r, IsExtremeRayOfPolyhedron Q r → ∃ t : ℝ, 0 < t ∧ ∃ v : Fin d → ℚ,
        (fun i => (v i : ℝ)) = t • r ∧ EncodingSize.rationalVector v ≤ B) →
      ∀ u : Fin (d+1) → ℝ, (∀ x ∈ Q, Fin.snoc x 1 ⬝ᵥ u ≤ 0) →
      (∃ x ∈ Q, Fin.snoc x 1 ⬝ᵥ u = 0) →
      ∃ q : Fin (d+1) → ℚ, EncodingSize.rationalVector q ≤ π.eval (d+1+(B+3)) ∧
        ∀ x ∈ Q, Fin.snoc x 1 ⬝ᵥ (fun i => (q i : ℝ)) ≤ 0 ∧
          (Fin.snoc x 1 ⬝ᵥ (fun i => (q i : ℝ)) = 0 ↔ Fin.snoc x 1 ⬝ᵥ u = 0) := by
  classical
  obtain ⟨π,hπ⟩ := smallSigns438
  refine ⟨π,?_⟩
  rintro d Q ⟨m,A,b,rfl⟩ hne hpt B hB hv hr u hu ⟨x₀,hx₀,hu₀⟩
  let C := polyhedron_le_set (homogenized_polyhedron_matrix A b) 0
  have hC : is_polyhedral_cone C :=
    is_polyhedral_cone_iff.mpr ⟨_,homogenized_polyhedron_matrix A b,rfl⟩
  obtain ⟨k,g,hg,he⟩ := existsExtremeRayGeneratingFamilyOfPointedPolyhedralCone C hC
    (homogenizedPolyhedronCone_pointed_of_pointed A b hne hpt)
  have step (j : Fin k) : ∃ t : ℝ, 0 < t ∧ ∃ v : Fin (d+1) → ℚ,
      (fun i => (v i : ℝ)) = t • g j ∧ (∀ i, EncodingSize.rational (v i) ≤ B) ∧
      (fun i => (v i : ℝ)) ⬝ᵥ u ≤ 0 := by
    rcases homogenizedExtremeRay_classification A b hne (he j) with ⟨hh,hx⟩|⟨hh,hy⟩
    · obtain ⟨v,hv',hsize⟩ := hv _ hx
      refine ⟨_,inv_pos.mpr hh,Fin.snoc v 1,?_,snocSize438 hsize ?_,?_⟩
      · funext i
        cases i using Fin.lastCases with
        | last => simp [hh.ne']
        | cast l => simpa [div_eq_mul_inv,mul_comm] using (congrFun hv' l).symm
      · exact le_trans (by decide : EncodingSize.rational 1 ≤ 3) hB
      · have hx' := (mem_extremePoints_iff_left.mp hx).1
        rw [hv'] at hx'
        simpa [dotProduct,Fin.sum_univ_castSucc] using hu _ hx'
    · obtain ⟨t,ht,v,hv',hsize⟩ := hr (Fin.init (g j)) hy
      refine ⟨t,ht,Fin.snoc v 0,?_,snocSize438 hsize ?_,?_⟩
      · funext i
        cases i using Fin.lastCases with
        | last => simp [hh]
        | cast l => simpa [Fin.init] using congrFun hv' l
      · exact le_trans (by decide : EncodingSize.rational 0 ≤ 3) hB
      · have hy' : Fin.init (g j) ∈ recessionCone (polyhedron_le_set A b) :=
          (isExtremeRayOfCone_iff.mp hy).isExtreme.subset (PointedCone.subset_hull (by simp))
        have h := hu _ ((mem_recessionCone_iff.mp hy') hx₀ t ht.le)
        rw [← hv'] at h
        simp [dotProduct,Fin.sum_univ_castSucc,add_mul,Finset.sum_add_distrib] at h hu₀ ⊢
        linarith
  choose t ht v heq hs hnu using step
  obtain ⟨q,hq,hq'⟩ := hπ B v u hs hnu
  let w := fun i => (q i : ℝ)
  have aux (i : Fin k) : g i ⬝ᵥ w ≤ 0 ∧ g i ⬝ᵥ u ≤ 0 ∧
      (g i ⬝ᵥ w = 0 ↔ g i ⬝ᵥ u = 0) := by
    have a := hq' i
    have b' := hnu i
    rw [heq,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at a
    rw [heq,smul_dotProduct,smul_eq_mul] at b'
    exact ⟨nonpos_of_mul_nonpos_right a.1 (ht i), nonpos_of_mul_nonpos_right b' (ht i),
      by simpa [mul_eq_zero,(ht i).ne'] using a.2⟩
  refine ⟨q,hq,?_⟩
  intro x hx
  let R : Matrix (Fin (d+1)) (Fin k) ℝ := fun i j => g j i
  have hm : Fin.snoc x 1 ∈ matrix_cone R := by
    change Fin.snoc x 1 ∈ finitely_generated_cone g
    rw [← hg]
    exact (mem_homogenized_polyhedron_cone_iff A b x).mpr hx
  obtain ⟨μ,hμ,hμx⟩ := mem_matrix_cone_iff.mp hm
  have expand (z : Fin (d+1) → ℝ) :
      Fin.snoc x 1 ⬝ᵥ z = ∑ j, μ j * (g j ⬝ᵥ z) := by
    rw [← hμx]
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum,R]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hw (i : Fin k) (_ : i ∈ Finset.univ) := mul_nonpos_of_nonneg_of_nonpos (hμ i) (aux i).1
  have hz (i : Fin k) (_ : i ∈ Finset.univ) := mul_nonpos_of_nonneg_of_nonpos (hμ i) (aux i).2.1
  rw [expand w, expand u]
  refine ⟨Finset.sum_nonpos hw,?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonpos hw, Finset.sum_eq_zero_iff_of_nonpos hz]
  exact forall_congr' fun i => forall_congr' fun _ => by simp only [mul_eq_zero,(aux i).2.2]

/-- Lemma 4.38. Given `A ∈ ℚ^(m × n)`, `G ∈ ℚ^(m × p)`, and `b ∈ ℚ^m`, let
`S := {(x, y) ∈ ℤ^n × ℝ^p | A x + G y ≤ b, x ≥ 0, y ≥ 0}`. If the encoding size of every
coefficient of `(A, G, b)` is at most `L`, then every facet `F` of `conv(S)` is defined on
`conv(S)` by a rational inequality `c · x + d · y ≤ δ` whose coefficient vector and right-hand
side have encoding size uniformly polynomially bounded by `n + p` and `L`. -/
theorem mixed_integer_hull_facets_have_polynomially_bounded_rational_defining_inequalities :
    ∃ π : Polynomial ℕ,
      ∀ {m n p : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (G : Matrix (Fin m) (Fin p) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ L)
        (hG : ∀ i : Fin m, ∀ j : Fin p, EncodingSize.rational (G i j) ≤ L)
        (hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
        (F : Set (MixedRealPoint n p))
        (hF : IsFacetOf (convexHull ℝ (nonnegative_rational_mixed_integer_points A G b)) F),
        ∃ c : Fin n → ℚ,
          ∃ d : Fin p → ℚ,
            ∃ δ : ℚ,
              (c ≠ 0 ∨ d ≠ 0) ∧
                (∀ xy : MixedRealPoint n p,
                  xy ∈ convexHull ℝ (nonnegative_rational_mixed_integer_points A G b) →
                    mixed_linear_objective
                        (fun i ↦ (c i : ℝ))
                        (fun j ↦ (d j : ℝ))
                        xy ≤
                      (δ : ℝ)) ∧
                F =
                  {xy | xy ∈ convexHull ℝ (nonnegative_rational_mixed_integer_points A G b) ∧
                    mixed_linear_objective
                        (fun i ↦ (c i : ℝ))
                        (fun j ↦ (d j : ℝ))
                        xy =
                      (δ : ℝ)} ∧
                EncodingSize.rationalVector c + EncodingSize.rationalVector d +
                  EncodingSize.rational δ ≤ π.eval (n + p + L) := by
  classical
  obtain ⟨πv, hπv⟩ :=
    mixed_integer_hull_extreme_points_have_polynomially_bounded_encoding_size
  obtain ⟨πr,hπr⟩ := flattenedNonnegativeMixedHullExtremeRays_havePolynomiallyBoundedEncoding
  obtain ⟨πs,hπs⟩ := boundedExposure438
  let X := Polynomial.X (R := ℕ)
  refine ⟨πs.comp (X + X + πv + πr.comp (X + 3) + 7), ?_⟩
  intro m n p A G b L hA hG hb F hF
  let P := convexHull ℝ (nonnegative_rational_mixed_integer_points A G b)
  have hP_nonempty : P.Nonempty := by
    rcases hF.1 with ⟨xy, hxyF⟩
    exact ⟨xy, hF.2.1.subset hxyF⟩
  have hP_nonnegative : ∀ xy ∈ P, 0 ≤ xy.1 ∧ 0 ≤ xy.2 := by
    intro xy hxy
    exact nonnegativeMixedIntegerHull_nonnegative hxy
  have hP_pointed : is_pointed P :=
    isPointed_of_nonempty_subset_mixedNonnegative hP_nonempty hP_nonnegative
  -- Record the already verified uniform rational representation of every extreme point.
  have hvertices :
      ∀ xy : MixedRealPoint n p, xy ∈ P.extremePoints ℝ →
        ∃ x : Fin n → ℤ,
          ∃ y : Fin p → ℚ,
            xy = ((fun i ↦ (x i : ℝ)), fun j ↦ (y j : ℝ)) ∧
              EncodingSize.rationalVector (fun i ↦ (x i : ℚ)) +
                EncodingSize.rationalVector y ≤ πv.eval (n + p + L) + n := by
    intro xy hxy
    rcases hπv A G b L hA hG hb xy hxy with ⟨x, y, hxyRep, hxySize⟩
    refine ⟨x, y, hxyRep, ?_⟩
    rw [rationalVector_intCast_encoding_eq]
    omega
  have hS : (nonnegative_rational_mixed_integer_points A G b).Nonempty := by
    by_contra h
    simp [P,Set.not_nonempty_iff_eq_empty.mp h] at hP_nonempty
  let e : MixedRealPoint n p ≃ₗ[ℝ] (Fin (n+p) → ℝ) :=
    (Fin.appendEquiv n p).toLinearEquiv
      (Theorem15Support.isLinearMap_appendEquiv (n := n) (p := p))
  have hpoly : is_polyhedron (e '' P) := by
    have hr : is_rational_polyhedron (e '' P) :=
      nonnegative_rational_mixed_integer_hull_is_rational_mixed_polyhedron A G b
    obtain ⟨q,M,c,hM⟩ := hr
    exact ⟨q,M.map (Rat.castHom ℝ),fun i => (c i : ℝ),hM⟩
  have hpt : is_pointed (e '' P) := by
    rw [is_pointed_iff_eq_zero_of_mem_linealitySpace] at hP_pointed ⊢
    intro r hr
    apply e.symm.injective
    rw [map_zero]
    apply hP_pointed
    rw [mem_linealitySpace_iff]
    intro x hx t
    obtain ⟨y,hy,he⟩ := mem_linealitySpace_iff.mp hr (Set.mem_image_of_mem e hx) t
    simpa [he] using (show e.symm (e y) ∈ P by simpa)
  let N := n+p+L
  let B := πv.eval N + πr.eval (N+3) + N + L + 3
  have hv : ∀ x ∈ (e '' P).extremePoints ℝ, ∃ v : Fin (n+p) → ℚ,
      x = (fun i => (v i : ℝ)) ∧ EncodingSize.rationalVector v ≤ B := by
    rw [← image_extremePoints e P]
    rintro _ ⟨xy,hxy,rfl⟩
    obtain ⟨x,y,h,hsize⟩ := hvertices xy hxy
    refine ⟨Fin.append (fun i => (x i : ℚ)) y,?_,?_⟩
    · rw [h]
      funext i
      change Fin.appendEquiv n p _ i = _
      refine Fin.addCases ?_ ?_ i <;> intro l <;> simp [Fin.appendEquiv]
    · simp only [EncodingSize.rationalVector_eq_sum,Fin.sum_univ_add,
        Fin.append_left,Fin.append_right] at hsize ⊢
      unfold B N
      omega
  have hr : ∀ r, IsExtremeRayOfPolyhedron (e '' P) r → ∃ t : ℝ, 0 < t ∧
      ∃ v : Fin (n+p) → ℚ, (fun i => (v i : ℝ)) = t • r ∧
        EncodingSize.rationalVector v ≤ B := by
    intro r h
    obtain ⟨t,ht,v,he,hsize⟩ := hπr A G b L hA hG hS r h
    refine ⟨t,ht,v,he,?_⟩
    unfold B N
    omega
  obtain ⟨x₀,hx₀⟩ := hF.1
  obtain ⟨l,hl⟩ := hF.2.1 hF.1
  have hmax : x₀ ∈ P ∧ ∀ y ∈ P, l y ≤ l x₀ := by rw [hl] at hx₀; exact hx₀
  let f : StrongDual ℝ (Fin (n+p) → ℝ) :=
    (l.toLinearMap.comp e.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨a,ha⟩ := strongDual_eq_dotProduct_fin f
  let u : Fin (n+p+1) → ℝ := Fin.snoc a (-l x₀)
  have hu (x : MixedRealPoint n p) : Fin.snoc (e x) 1 ⬝ᵥ u = l x - l x₀ := by
    rw [dotProduct_comm]
    have h : l x = a ⬝ᵥ e x := by simpa [f] using ha (e x)
    simp [u,dotProduct,Fin.sum_univ_castSucc,sub_eq_add_neg,h]
  obtain ⟨q,hsize,hq⟩ := hπs _ hpoly (hP_nonempty.image e) hpt B (by unfold B; omega)
    hv hr u (by
      rintro _ ⟨x,hx,rfl⟩
      rw [hu]
      exact sub_nonpos.mpr (hmax.2 x hx))
    ⟨e x₀,Set.mem_image_of_mem e hmax.1,by rw [hu,sub_self]⟩
  let c := fun i : Fin n => q (Fin.castAdd p i).castSucc
  let d := fun j : Fin p => q (Fin.natAdd n j).castSucc
  let δ := -q (Fin.last (n+p))
  let obj := mixed_linear_objective (fun i => (c i : ℝ)) (fun j => (d j : ℝ))
  have he (x : MixedRealPoint n p) :
      Fin.snoc (e x) 1 ⬝ᵥ (fun i => (q i : ℝ)) = obj x - (δ : ℝ) := by
    rw [dotProduct_comm]
    change (fun i => (q i : ℝ)) ⬝ᵥ Fin.snoc (Fin.appendEquiv n p x) 1 = _
    simp [obj,mixed_linear_objective,dotProduct,Fin.sum_univ_castSucc,Fin.sum_univ_add,
      Fin.appendEquiv,c,d,δ]
  have hobj (x) (hx : x ∈ P) : obj x ≤ (δ : ℝ) ∧ (obj x = (δ : ℝ) ↔ l x = l x₀) := by
    have h := hq (e x) (Set.mem_image_of_mem e hx)
    rwa [he,hu,sub_nonpos,sub_eq_zero,sub_eq_zero] at h
  have hface : F = {x | x ∈ P ∧ obj x = (δ : ℝ)} := by
    rw [hl]
    ext x
    refine and_congr_right fun hx => ?_
    rw [(hobj x hx).2]
    exact ⟨fun h => le_antisymm (hmax.2 x hx) (h x₀ hmax.1),
      fun h y hy => h.symm ▸ hmax.2 y hy⟩
  refine ⟨c,d,δ,?_,fun x hx => (hobj x hx).1,hface,?_⟩
  · by_contra! h
    have hz (x) : obj x = 0 := by simp [obj,h.1,h.2,mixed_linear_objective]
    have hd := (hobj x₀ hmax.1).2.mpr rfl
    have heq : F = P := by rw [hface]; ext x; simp [← hd,hz]
    have hdims := hF.2.2
    rw [heq] at hdims
    exact Nat.succ_ne_self _ hdims
  · have henc : EncodingSize.rationalVector c + EncodingSize.rationalVector d +
        EncodingSize.rational δ = EncodingSize.rationalVector q := by
      simp [EncodingSize.rationalVector_eq_sum,Fin.sum_univ_castSucc,Fin.sum_univ_add,
        c,d,δ,EncodingSize.rational_eq]
    rw [henc]
    convert hsize using 1
    simp [X,Polynomial.eval_comp,B,N]
    <;> ring

end Lemma438

#print axioms mixed_integer_hull_facets_have_polynomially_bounded_rational_defining_inequalities
