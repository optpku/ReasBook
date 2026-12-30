/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_1_remark_1_1.Encoding
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_4_4.ch3_sec3_4_4_definition_3_4_4_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_5_1.ch3_sec3_5_1_proposition_3_12
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_5_2.ch3_sec3_5_2_theorem_3_13
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_1.ch4_sec4_1_theorem_4_1

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_13.ch3_sec3_13_theorem_3_38

open scoped BigOperators Matrix Pointwise

-- Domain-style sampling for this refine pass:
-- * primary domain: finite vertex-ray descriptions of rational polyhedra
-- * source-facing theorem surface: `convexHull ℝ (...) + cone (...)`
-- * encoding-size owner reuse: Chapter 1.3.1 `EncodingSize.rational` /
--   `EncodingSize.rationalVector`
-- * polyhedral owner reuse: Chapter 4.1 `rational_matrix_polyhedron` and Chapter 3 `cone`

/-- Helper for Theorem 3.39: every entry of the lifted real vertex-ray matrix is a rational cast,
because each visible coordinate is copied from a rational vertex/ray entry and the final row uses
only the constants `0` and `1`. -/
lemma liftedVertexRayMatrixEntriesAreRational
    {n p q : ℕ} (vertices : Fin p → Fin n → ℚ) (rays : Fin q → Fin n → ℚ) :
    ∀ i j,
      ∃ q : ℚ,
        lifted_vertex_ray_matrix
            (fun a b ↦ (vertices a b : ℝ))
            (fun a b ↦ (rays a b : ℝ)) i j =
          (q : ℝ) := by
  intro i j
  -- Split the lifted column into a vertex or ray column and then inspect the visible/last row.
  cases hcol : finSumFinEquiv.symm j with
  | inl a =>
      cases i using Fin.lastCases with
      | last =>
          refine ⟨1, ?_⟩
          simp [lifted_vertex_ray_matrix, hcol]
      | cast i' =>
          refine ⟨vertices a i', ?_⟩
          simp [lifted_vertex_ray_matrix, hcol]
  | inr b =>
      cases i using Fin.lastCases with
      | last =>
          refine ⟨0, ?_⟩
          simp [lifted_vertex_ray_matrix, hcol]
      | cast i' =>
          refine ⟨rays b i', ?_⟩
          simp [lifted_vertex_ray_matrix, hcol]

/-- Helper for Theorem 3.39: membership in the vertex-ray Minkowski sum is equivalent to
membership in the lifted rational matrix cone after transporting the lifted matrix through its
rational cast presentation. -/
lemma memLiftedVertexRayCone_iff
    {n p q : ℕ}
    (vertices : Fin p → Fin n → ℚ)
    (rays : Fin q → Fin n → ℚ)
    (Rlift : Matrix (Fin (n + 1)) (Fin (p + q)) ℚ)
    (hRlift :
      lifted_vertex_ray_matrix
          (fun i k ↦ (vertices i k : ℝ))
          (fun j k ↦ (rays j k : ℝ)) =
        Rlift.map (Rat.castHom ℝ))
    {x : Fin n → ℝ} :
    x ∈ convexHull ℝ (Set.range fun i : Fin p ↦ fun k ↦ (vertices i k : ℝ)) +
        cone (Set.range fun j : Fin q ↦ fun k ↦ (rays j k : ℝ)) ↔
      Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
        ((matrix_cone (Rlift.map (Rat.castHom ℝ)) :
          PointedCone ℝ (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ)) := by
  -- Rewrite the source-facing cone owner to Theorem 3.13's finite-cone API, then transport the
  -- lifted matrix along the rational cast equality.
  simpa [finitely_generated_cone, hRlift] using
    (mem_polytope_add_finitely_generated_cone_iff_mem_lifted_vertex_ray_matrix_cone
      (v := fun i k ↦ (vertices i k : ℝ))
      (rays := fun j k ↦ (rays j k : ℝ))
      (x := x))

namespace Polar339

open EncodingSize

lemma coordinate {d : ℕ} (v : Fin d → ℚ) (i : Fin d) :
    rational (v i) ≤ rationalVector v :=
  Finset.single_le_sum (f := fun j => rational (v j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Intersect the polar with the unit box. Only 0, 1 and -1 are added to the data. -/
lemma box {d k B : ℕ} (R : Matrix (Fin d) (Fin k) ℚ)
    (h : ∀ i j, rational (R i j) ≤ B) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin d) ℚ, ∃ b : Fin m → ℚ,
      (∀ i j, rational (A i j) ≤ B + 3) ∧ (∀ i, rational (b i) ≤ B + 3) ∧
      ∀ u, u ∈ rational_matrix_polyhedron A b ↔
        u ᵥ* R.map (Rat.castHom ℝ) ≤ 0 ∧ ∀ i, |u i| ≤ 1 := by
  classical
  let I := Fin k ⊕ (Fin d ⊕ Fin d)
  let e := Fintype.equivFin I
  let a : I → Fin d → ℚ := Sum.elim (fun j i => R i j)
    (Sum.elim (fun j i => if i = j then 1 else 0) (fun j i => if i = j then -1 else 0))
  let c : I → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)
  let A : Matrix (Fin (Fintype.card I)) (Fin d) ℚ := fun t => a (e.symm t)
  let b := fun t => c (e.symm t)
  have h0 : rational 0 ≤ B + 3 := le_trans (show rational 0 ≤ 3 by decide) (Nat.le_add_left _ _)
  have h1 : rational 1 ≤ B + 3 := le_trans (show rational 1 ≤ 3 by decide) (Nat.le_add_left _ _)
  have hn : rational (-1) ≤ B + 3 := le_trans (show rational (-1) ≤ 3 by decide) (Nat.le_add_left _ _)
  refine ⟨_,A,b,?_,?_,?_⟩
  · intro i j
    change rational (a (e.symm i) j) ≤ _
    rcases e.symm i with t|t|t
    · exact (h j t).trans (Nat.le_add_right _ _)
    · by_cases hj : j = t <;> simp only [a,Sum.elim_inr,Sum.elim_inl,hj] <;> assumption
    · by_cases hj : j = t <;> simp only [a,Sum.elim_inr,hj] <;> assumption
  · intro i
    unfold b
    rcases e.symm i with t|t
    · exact h0
    · exact h1
  · intro u
    let row := fun t => ((A.map (Rat.castHom ℝ)) *ᵥ u) (e t) ≤ (b (e t) : ℝ)
    have first (j : Fin k) : row (.inl j) ↔ (u ᵥ* R.map (Rat.castHom ℝ)) j ≤ 0 := by
      simp [row,A,b,a,c,Matrix.mulVec,Matrix.vecMul,dotProduct,mul_comm]
    have upper (j : Fin d) : row (.inr (.inl j)) ↔ u j ≤ 1 := by
      simp [row,A,b,a,c,Matrix.mulVec,dotProduct,apply_ite Rat.cast,ite_mul]
    have lower (j : Fin d) : row (.inr (.inr j)) ↔ -1 ≤ u j := by
      simp [row,A,b,a,c,Matrix.mulVec,dotProduct,apply_ite Rat.cast,ite_mul,neg_le]
    constructor
    · intro hu
      exact ⟨fun j => (first j).mp (hu _),fun j =>
        abs_le.mpr ⟨(lower j).mp (hu _),(upper j).mp (hu _)⟩⟩
    · rintro ⟨hu,hb⟩ i
      obtain ⟨t,rfl⟩ := e.surjective i
      rcases t with j|j|j
      · exact (first j).mpr (hu j)
      · exact (upper j).mpr (abs_le.mp (hb j)).2
      · exact (lower j).mpr (abs_le.mp (hb j)).1

/-- Every extreme point exposes a distinct singleton face. -/
lemma finite {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    ((polyhedron_le_set A b).extremePoints ℝ).Finite := by
  refine Set.Finite.of_injOn (f := fun x => ({x} : Set (Fin d → ℝ))) ?_
    Set.singleton_injective.injOn (polyhedron_finite_faces (P := polyhedron_le_set A b) ⟨m,A,b,rfl⟩)
  exact fun _ hx => minimal_face_isExposed_of_polyhedron A b _
    (singleton_minimalFace_of_mem_extremePoints A b hx)

lemma compact_convex {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hb : ∀ x ∈ polyhedron_le_set A b, ∀ i, |x i| ≤ 1) :
    IsCompact (polyhedron_le_set A b) ∧ Convex ℝ (polyhedron_le_set A b) := by
  have hc : IsClosed (polyhedron_le_set A b) := by
    change IsClosed {x | A *ᵥ x ≤ b}
    exact isClosed_le (by unfold Matrix.mulVec dotProduct; fun_prop) continuous_const
  refine ⟨isCompact_Icc.of_isClosed_subset hc
    (s := Set.Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1)) ?_, ?_⟩
  · exact fun x hx => ⟨fun i => (abs_le.mp (hb x hx i)).1,fun i => (abs_le.mp (hb x hx i)).2⟩
  · intro x hx y hy a c ha hc' he
    change A *ᵥ (a • x + c • y) ≤ b
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx i) ha, mul_le_mul_of_nonneg_left (hy i) hc',
      congrArg (fun t => t * b i) he]


/-- The box restriction loses no separating normals, since the test is homogeneous. -/
lemma test {d k : ℕ} (R : Matrix (Fin d) (Fin k) ℝ) (Q : Set (Fin d → ℝ))
    (hQ : ∀ u, u ∈ Q ↔ u ᵥ* R ≤ 0 ∧ ∀ i, |u i| ≤ 1)
    (hc : IsCompact Q) (hv : Convex ℝ Q) (x : Fin d → ℝ) :
    x ∈ matrix_cone R ↔ ∀ u ∈ Q.extremePoints ℝ, u ⬝ᵥ x ≤ 0 := by
  have hf := feasible_nonnegative_linear_system_iff_nonpositive_row_multipliers R x
  rw [mem_matrix_cone_iff]
  constructor
  · rintro ⟨v,hv',he⟩ u hu
    exact hf.mp ⟨v,he,hv'⟩ u ((hQ u).mp hu.1).1
  · intro h
    let H := {u : Fin d → ℝ | u ⬝ᵥ x ≤ 0}
    have hclosed : IsClosed H := isClosed_le (by unfold dotProduct; fun_prop) continuous_const
    have hconv : Convex ℝ H := convex_halfSpace_le (f := fun u => u ⬝ᵥ x)
      ⟨fun _ _ => add_dotProduct _ _ _,fun _ _ => smul_dotProduct _ _ _⟩ 0
    have hsub : Q ⊆ H := by
      rw [← closure_convexHull_extremePoints hc hv]
      exact closure_minimal (convexHull_min (fun u hu => h u hu) hconv) hclosed
    suffices ∀ u, u ᵥ* R ≤ 0 → u ⬝ᵥ x ≤ 0 by
      obtain ⟨v,he,hv'⟩ := hf.mpr this
      exact ⟨v,hv',he⟩
    intro u hu
    let s := 1 + ∑ i, |u i|
    have hs : 0 < s := by unfold s; positivity
    have hmem : s⁻¹ • u ∈ Q := by
      apply (hQ _).mpr
      constructor
      · rw [Matrix.smul_vecMul]
        exact fun i => mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hs).le (hu i)
      · intro i
        rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,
          mul_one]
        exact (Finset.single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    have hle : (s⁻¹ • u) ⬝ᵥ x ≤ 0 := hsub hmem
    rw [smul_dotProduct, smul_eq_mul,inv_mul_le_iff₀ hs,mul_zero] at hle
    exact hle

/-- A uniform bound for normals of finitely generated cones, independent of the
number of generators. The polynomial is fixed by Theorem 3.38. -/
theorem uniform :
    ∃ π : Polynomial ℕ, ∀ {d k B : ℕ} (R : Matrix (Fin d) (Fin k) ℚ),
      (∀ i j, rational (R i j) ≤ B) →
      ∃ m : ℕ, ∃ M : Matrix (Fin m) (Fin d) ℚ,
        (matrix_cone (R.map (Rat.castHom ℝ)) : Set (Fin d → ℝ)) =
          matrix_polyhedral_cone (M.map (Rat.castHom ℝ)) ∧
        ∀ i j, rational (M i j) ≤ π.eval (d + (B + 3)) := by
  classical
  obtain ⟨π,hπ⟩ := rational_vertices_have_polynomially_bounded_encoding_size
  refine ⟨π,?_⟩
  intro d k B R hR
  obtain ⟨m,A,b,hA,hb,hQ⟩ := box R hR
  let Q := rational_matrix_polyhedron A b
  obtain ⟨hc,hv⟩ := compact_convex (A.map (Rat.castHom ℝ)) (fun i => (b i : ℝ))
    (fun u hu => ((hQ u).mp hu).2)
  let X := ↥(Q.extremePoints ℝ)
  letI : Fintype X := (finite (A.map (Rat.castHom ℝ)) (fun i => (b i : ℝ))).fintype
  let e := Fintype.equivFin X
  choose v he hl using fun i => hπ A b (B + 3) hA hb (e.symm i).val (e.symm i).property
  let M : Matrix (Fin (Fintype.card X)) (Fin d) ℚ := v
  refine ⟨_,M,?_, fun i j => (coordinate (v i) j).trans (hl i)⟩
  ext x
  change x ∈ matrix_cone (R.map (Rat.castHom ℝ)) ↔ M.map (Rat.castHom ℝ) *ᵥ x ≤ 0
  rw [test _ Q hQ hc hv]
  have row (i) : (M.map (Rat.castHom ℝ) *ᵥ x) i = (e.symm i).val ⬝ᵥ x := by
    rw [he i]
    rfl
  constructor
  · intro h i
    rw [row]
    exact h _ (e.symm i).property
  · intro h u hu
    have hh := h (e ⟨u,hu⟩)
    rw [row,Equiv.symm_apply_apply] at hh
    exact hh

end Polar339

lemma lifted_bound339 {n p q L : ℕ}
    (vertices : Fin p → Fin n → ℚ) (rays : Fin q → Fin n → ℚ)
    (hv : ∀ i, EncodingSize.rationalVector (vertices i) ≤ L)
    (hr : ∀ j, EncodingSize.rationalVector (rays j) ≤ L)
    (R : Matrix (Fin (n + 1)) (Fin (p + q)) ℚ)
    (he : lifted_vertex_ray_matrix (fun i k ↦ (vertices i k : ℝ))
        (fun j k ↦ (rays j k : ℝ)) = R.map (Rat.castHom ℝ)) :
    ∀ i j, EncodingSize.rational (R i j) ≤ L + 3 := by
  intro i j
  have h := congrFun (congrFun he i) j
  cases hcol : finSumFinEquiv.symm j with
  | inl a =>
    cases i using Fin.lastCases with
    | last =>
      simp [lifted_vertex_ray_matrix,hcol] at h
      norm_cast at h
      rw [← h]
      exact le_trans (show EncodingSize.rational 1 ≤ 3 by decide) (Nat.le_add_left _ _)
    | cast t =>
      simp [lifted_vertex_ray_matrix,hcol] at h
      rw [← h]
      exact (Polar339.coordinate _ t).trans ((hv a).trans (Nat.le_add_right _ _))
  | inr a =>
    cases i using Fin.lastCases with
    | last =>
      simp [lifted_vertex_ray_matrix,hcol] at h
      norm_cast at h
      rw [← h]
      exact le_trans (show EncodingSize.rational 0 ≤ 3 by decide) (Nat.le_add_left _ _)
    | cast t =>
      simp [lifted_vertex_ray_matrix,hcol] at h
      rw [← h]
      exact (Polar339.coordinate _ t).trans ((hr a).trans (Nat.le_add_right _ _))

/-- Theorem 3.39. If a polyhedron is given as the Minkowski sum of the convex hull of finitely many
rational vertices and the cone generated by finitely many rational rays, and each input vector has
encoding size at most `L`, then the same set admits a rational matrix description whose entries and
right-hand-side coordinates have encoding size bounded by a polynomial in `n` and `L`. -/
theorem uniform_encoding_bound339 :
    ∃ π : Polynomial ℕ, ∀
    {n p q : ℕ}
    (vertices : Fin p → Fin n → ℚ)
    (rays : Fin q → Fin n → ℚ)
    (L : ℕ)
    (_h_vertices : ∀ i : Fin p, EncodingSize.rationalVector (vertices i) ≤ L)
    (_h_rays : ∀ j : Fin q, EncodingSize.rationalVector (rays j) ≤ L),
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
      convexHull ℝ (Set.range fun i : Fin p ↦ fun k ↦ (vertices i k : ℝ)) +
          cone (Set.range fun j : Fin q ↦ fun k ↦ (rays j k : ℝ)) =
        rational_matrix_polyhedron A b ∧
      (∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ π.eval (n + L)) ∧
      ∀ i : Fin m, EncodingSize.rational (b i) ≤ π.eval (n + L) := by
  obtain ⟨π,hπ⟩ := Polar339.uniform
  refine ⟨π.comp (Polynomial.X + Polynomial.C 7),?_⟩
  intro n p q vertices rays L h_vertices h_rays
  let Lreal : Matrix (Fin (n + 1)) (Fin (p + q)) ℝ :=
    lifted_vertex_ray_matrix
      (fun i k ↦ (vertices i k : ℝ))
      (fun j k ↦ (rays j k : ℝ))
  have hLreal_rat : ∀ i j, ∃ q : ℚ, Lreal i j = (q : ℝ) := by
    intro i j
    simpa [Lreal] using liftedVertexRayMatrixEntriesAreRational vertices rays i j
  obtain ⟨Rlift,hRlift⟩ := matrix_eq_rat_cast_of_entrywise_rational hLreal_rat
  obtain ⟨m,M,hM,hbound⟩ := hπ Rlift
    (lifted_bound339 vertices rays h_vertices h_rays Rlift hRlift)
  have he : (π.comp (Polynomial.X + Polynomial.C 7)).eval (n + L) =
      π.eval (n + 1 + (L + 3 + 3)) := by
    rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    congr 1
    omega
  let A : Matrix (Fin m) (Fin n) ℚ := fun i j ↦ M i j.castSucc
  let b : Fin m → ℚ := fun i ↦ -M i (Fin.last n)
  rw [he]
  refine ⟨m,A,b,?_,fun i j => hbound i j.castSucc,?_⟩
  case refine_2 =>
    intro i
    simpa [b] using hbound i (Fin.last n)
  -- Translate the vertex-ray set into the lifted cone, replace that cone by its rational
  -- homogeneous presentation, and then slice at height `1`.
  have hlifted :
      convexHull ℝ (Set.range fun i : Fin p ↦ fun k ↦ (vertices i k : ℝ)) +
          cone (Set.range fun j : Fin q ↦ fun k ↦ (rays j k : ℝ)) =
        {x : Fin n → ℝ |
          Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
            ((matrix_cone (Rlift.map (Rat.castHom ℝ)) :
              PointedCone ℝ (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ))} := by
    ext x
    exact memLiftedVertexRayCone_iff vertices rays Rlift hRlift
  have hpolyhedral :
      {x : Fin n → ℝ |
          Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
            ((matrix_cone (Rlift.map (Rat.castHom ℝ)) :
              PointedCone ℝ (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ))} =
        {x : Fin n → ℝ |
          Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
            matrix_polyhedral_cone (M.map (Rat.castHom ℝ))} := by
    ext x
    rw [hM]
  have hslice :
      {x : Fin n → ℝ |
          Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
            matrix_polyhedral_cone (M.map (Rat.castHom ℝ))} =
        rational_matrix_polyhedron A b := by
    -- The homogeneous system `M *ᵥ z ≤ 0` becomes `A *ᵥ x ≤ b` on the slice `z_(n+1) = 1`.
    simpa [A, b, rational_matrix_polyhedron, matrix_polyhedral_cone] using
      (slice_one_homogeneous_polyhedron_eq_polyhedron (M.map (Rat.castHom ℝ)))
  exact hlifted.trans (hpolyhedral.trans hslice)

/-- Pointwise specialization of the uniform theorem. -/
theorem exists_rational_matrix_polyhedron_of_bounded_rational_vrepresentation_encoding
    {n p q : ℕ}
    (vertices : Fin p → Fin n → ℚ)
    (rays : Fin q → Fin n → ℚ)
    (L : ℕ)
    (h_vertices : ∀ i : Fin p, EncodingSize.rationalVector (vertices i) ≤ L)
    (h_rays : ∀ j : Fin q, EncodingSize.rationalVector (rays j) ≤ L) :
    ∃ π : Polynomial ℕ, ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
      convexHull ℝ (Set.range fun i : Fin p ↦ fun k ↦ (vertices i k : ℝ)) +
          cone (Set.range fun j : Fin q ↦ fun k ↦ (rays j k : ℝ)) =
        rational_matrix_polyhedron A b ∧
      (∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ π.eval (n + L)) ∧
      ∀ i : Fin m, EncodingSize.rational (b i) ≤ π.eval (n + L) := by
  obtain ⟨π,hπ⟩ := uniform_encoding_bound339
  exact ⟨π,hπ vertices rays L h_vertices h_rays⟩
