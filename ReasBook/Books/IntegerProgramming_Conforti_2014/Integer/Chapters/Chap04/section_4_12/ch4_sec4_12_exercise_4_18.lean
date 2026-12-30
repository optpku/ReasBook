/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.LinearAlgebra.Pi
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.RingTheory.Localization.Rat
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_10.ch3_sec3_10_theorem_3_34
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_1.ch4_sec4_1_theorem_4_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_2.ch4_sec4_2_theorem_4_4
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4.ch4_sec4_4_theorem_4_18
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_12.ch4_sec4_12_exercise_4_18_support

-- Declarations for this item will be appended below by the statement pipeline.

open scoped Matrix

-- Semantic search note: `lean_leansearch` confirmed that mathlib's canonical owner here is
-- `SimpleGraph.incMatrix`, so the source-facing polyhedron keeps graph edge coordinates and
-- restricts the incidence matrix to `G.edgeSet`.

universe u

noncomputable section Exercise418

section Exercise418

variable {V : Type u} [Finite V]
variable (G : SimpleGraph V)

/-- The edge-indexed incidence matrix of `G`, obtained by restricting `SimpleGraph.incMatrix` to
the actual edges of `G`. -/
private abbrev graphEdgeIncMatrix
    [DecidableEq V] [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] :
    Matrix V G.edgeSet R :=
  (G.incMatrix R).submatrix id Subtype.val

/-- The graph-indexed polyhedron `{x : A_G x ≤ b}` in the edge coordinates of `G`. -/
def graph_edge_incidence_polyhedron
    (b : V → ℚ) : Set (G.edgeSet → ℝ) :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  {x | graphEdgeIncMatrix G ℝ *ᵥ x ≤ fun v ↦ (b v : ℝ)}

/-- Helper for Exercise 4.18: every coordinate of `b` is an even integer. -/
private lemma exists_even_integer_rhs
    (b : V → ℚ)
    (hb : ∀ v, IsLocalization.IsInteger ℤ (b v / 2)) :
    ∃ bHalf : V → ℤ, ∀ v, b v = (2 * bHalf v : ℚ) := by
  choose bHalf hbHalf using hb
  refine ⟨bHalf, ?_⟩
  intro v
  have hEq : (bHalf v : ℚ) = b v / 2 := hbHalf v
  calc
    b v = 2 * (b v / 2) := by ring
    _ = (2 * bHalf v : ℚ) := by rw [← hEq]

/-- Helper for Exercise 4.18: native membership in the graph-incidence polyhedron is exactly the
fixed rowwise incidence inequality. -/
private theorem graphEdgeIncidencePolyhedron_mem_iff_rowwise
    (b : V → ℚ) {x : G.edgeSet → ℝ} :
    x ∈ graph_edge_incidence_polyhedron G b ↔
      let _ := Classical.decEq V
      let _ := Classical.decRel G.Adj
      (graphEdgeIncMatrix G ℝ).mulVec x ≤ fun v ↦ (b v : ℝ) := by
  -- Freeze the native owner spelling once so later transport never unfolds this definition again.
  rfl

section FinitePresentation

variable [Fintype V]

local instance ex418Inst0 : DecidableEq V := Classical.decEq V
local instance ex418Inst1 : DecidableRel G.Adj := Classical.decRel G.Adj
local instance ex418Inst2 : Fintype (Sym2 V) := CategoryTheory.FinCategory.fintypeObj
local instance ex418Inst3 : Fintype G.edgeSet := SimpleGraph.fintypeEdgeSet (G := G)
/-- Helper for Exercise 4.18: reindex native edge-coordinate vectors by the canonical finite
enumeration of `G.edgeSet`. -/
private noncomputable def graphEdgeCoordinates
    (x : G.edgeSet → ℝ) : Fin (Nat.card G.edgeSet) → ℝ :=
  fun j ↦ x ((Finite.equivFin G.edgeSet).symm j)

/-- Helper for Exercise 4.18: the inverse coordinate reindexing sends `Fin`-indexed vectors back
to the native `G.edgeSet` coordinates. -/
private noncomputable abbrev graphEdgeCoordinateReindex :
    (Fin (Nat.card G.edgeSet) → ℝ) ≃ₗ[ℝ] (G.edgeSet → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (Finite.equivFin G.edgeSet)

/-- Helper for Exercise 4.18: evaluating the reindexed coordinate vector at an edge recovers the
corresponding finite coordinate. -/
@[simp] private theorem graphEdgeCoordinateReindex_apply
    (y : Fin (Nat.card G.edgeSet) → ℝ) (e : G.edgeSet) :
    graphEdgeCoordinateReindex (G := G) y e = y ((Finite.equivFin G.edgeSet) e) := by
  -- This is the defining formula of `LinearEquiv.funCongrLeft`.
  rw [graphEdgeCoordinateReindex, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- Helper for Exercise 4.18: reindexing native edge coordinates to `Fin` and back is the
identity. -/
@[simp] private theorem graphEdgeCoordinateReindex_graphEdgeCoordinates
    (x : G.edgeSet → ℝ) :
    graphEdgeCoordinateReindex (G := G) (graphEdgeCoordinates (G := G) x) = x := by
  -- The native coordinate map is the inverse of the chosen `funCongrLeft` equivalence.
  change graphEdgeCoordinateReindex (G := G) ((graphEdgeCoordinateReindex (G := G)).symm x) = x
  exact LinearEquiv.apply_symm_apply (graphEdgeCoordinateReindex (G := G)) x

/-- Helper for Exercise 4.18: reindexing a `Fin`-indexed edge vector to native coordinates and
back is also the identity. -/
@[simp] private theorem graphEdgeCoordinates_graphEdgeCoordinateReindex
    (y : Fin (Nat.card G.edgeSet) → ℝ) :
    graphEdgeCoordinates (G := G) (graphEdgeCoordinateReindex (G := G) y) = y := by
  -- This is the inverse identity for the same coordinate equivalence.
  change (graphEdgeCoordinateReindex (G := G)).symm
      (graphEdgeCoordinateReindex (G := G) y) = y
  exact LinearEquiv.symm_apply_apply (graphEdgeCoordinateReindex (G := G)) y

/-- Helper for Exercise 4.18: casting the rational incidence matrix to `ℝ` recovers the real
incidence matrix. -/
private lemma graphEdgeIncMatrix_ratCast :
    (graphEdgeIncMatrix G ℚ).map (Rat.castHom ℝ) = graphEdgeIncMatrix G ℝ := by
  -- Both matrices encode the same `0,1` incidence pattern after coercion to `ℝ`.
  ext v e
  by_cases h : (e : Sym2 V) ∈ G.incidenceSet v
  · simp [graphEdgeIncMatrix, Matrix.submatrix_apply,
      G.incMatrix_of_mem_incidenceSet (R := ℚ) h,
      G.incMatrix_of_mem_incidenceSet (R := ℝ) h]
  · simp [graphEdgeIncMatrix, Matrix.submatrix_apply,
      G.incMatrix_of_notMem_incidenceSet (R := ℚ) h,
      G.incMatrix_of_notMem_incidenceSet (R := ℝ) h]

/-- Helper for Exercise 4.18: the `Fin`-reindexed incidence matrix computes the same row sums as
the native `G.edgeSet`-indexed incidence matrix after coordinate transport. -/
private lemma reindexedGraphEdgeIncMatrix_mulVec_apply
    (y : Fin (Nat.card G.edgeSet) → ℝ) (v : V) :
    ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
        (graphEdgeIncMatrix G ℚ)).map (Rat.castHom ℝ)) *ᵥ y) ((Finite.equivFin V) v)) =
      ((graphEdgeIncMatrix G ℝ).mulVec (graphEdgeCoordinateReindex (G := G) y)) v := by
  -- Expand the reindexed matrix-vector product and reindex the finite column sum back to
  -- `G.edgeSet`.
  calc
    ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
        (graphEdgeIncMatrix G ℚ)).map (Rat.castHom ℝ)) *ᵥ y) ((Finite.equivFin V) v)) =
        ∑ j : Fin (Nat.card G.edgeSet),
          ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
              (graphEdgeIncMatrix G ℚ)).map (Rat.castHom ℝ)) ((Finite.equivFin V) v) j) * y j) := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ e : G.edgeSet, (((graphEdgeIncMatrix G ℚ) v e : ℝ) * y ((Finite.equivFin G.edgeSet) e)) := by
          refine Fintype.sum_equiv (Finite.equivFin G.edgeSet).symm _ _ ?_
          intro e
          rw [Equiv.apply_symm_apply]
          rw [Matrix.reindex_apply]
          simp [graphEdgeIncMatrix]
    _ = ∑ e : G.edgeSet, (graphEdgeIncMatrix G ℝ) v e * graphEdgeCoordinateReindex (G := G) y e := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases h : (e : Sym2 V) ∈ G.incidenceSet v
          · rw [graphEdgeCoordinateReindex_apply]
            simp [graphEdgeIncMatrix, G.incMatrix_of_mem_incidenceSet (R := ℚ) h,
              G.incMatrix_of_mem_incidenceSet (R := ℝ) h]
          · rw [graphEdgeCoordinateReindex_apply]
            simp [graphEdgeIncMatrix, G.incMatrix_of_notMem_incidenceSet (R := ℚ) h,
              G.incMatrix_of_notMem_incidenceSet (R := ℝ) h]
    _ = ((graphEdgeIncMatrix G ℝ).mulVec (graphEdgeCoordinateReindex (G := G) y)) v := by
          simp [Matrix.mulVec, dotProduct]

/-- Helper for Exercise 4.18: a single native row inequality is equivalent to the corresponding
row inequality in the `Fin`-indexed presentation. -/
private lemma graphEdgeCoordinateReindex_rowBound_iff
    (b : V → ℚ) (y : Fin (Nat.card G.edgeSet) → ℝ) (v : V) :
    ((graphEdgeIncMatrix G ℝ).mulVec (graphEdgeCoordinateReindex (G := G) y)) v ≤ (b v : ℝ) ↔
      ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
          (graphEdgeIncMatrix G ℚ)).map (Rat.castHom ℝ)) *ᵥ y) ((Finite.equivFin V) v)) ≤
        (b v : ℝ) := by
  -- The rowwise transport is exactly the previously proved `mulVec` reindexing identity.
  rw [reindexedGraphEdgeIncMatrix_mulVec_apply (G := G) y v]

/-- Helper for Exercise 4.18: the canonical edge-coordinate reindexing identifies the native
graph-incidence polyhedron with its `Fin`-indexed rational presentation. -/
private theorem graphEdgeCoordinateReindex_mem_incidencePresentation_iff
    (b : V → ℚ) {y : Fin (Nat.card G.edgeSet) → ℝ} :
    graphEdgeCoordinateReindex (G := G) y ∈ graph_edge_incidence_polyhedron G b ↔
      y ∈
        rational_matrix_polyhedron
          (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
            (graphEdgeIncMatrix G ℚ))
          (fun i ↦ b ((Finite.equivFin V).symm i)) := by
  -- Route correction: translate membership on each row separately instead of chasing a global
  -- owner-invariance theorem for the native `mulVec`.
  simp [graph_edge_incidence_polyhedron, rational_matrix_polyhedron]
  constructor
  · intro hx i
    let v : V := (Finite.equivFin V).symm i
    -- Read the native inequality at the vertex represented by `i`, then transport that row.
    have hv : ((graphEdgeIncMatrix G ℝ).mulVec (graphEdgeCoordinateReindex (G := G) y)) v ≤
        (b v : ℝ) := by
      simpa using hx v
    have hv' :
        ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
            (graphEdgeIncMatrix G ℚ)).map (Rat.castHom ℝ)) *ᵥ y) ((Finite.equivFin V) v)) ≤
          (b v : ℝ) :=
      (graphEdgeCoordinateReindex_rowBound_iff (G := G) b y v).1 hv
    simpa [v] using hv'
  · intro hy v
    -- Evaluate the `Fin`-indexed row inequality at the coordinate corresponding to `v`.
    have hv :
        ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
            (graphEdgeIncMatrix G ℚ)).map (Rat.castHom ℝ)) *ᵥ y) ((Finite.equivFin V) v)) ≤
          (b v : ℝ) := by
      simpa using hy ((Finite.equivFin V) v)
    simpa using (graphEdgeCoordinateReindex_rowBound_iff (G := G) b y v).2 hv

/-- Helper for Exercise 4.18: reindexing integer lattice points along a coordinate equivalence
preserves the integer-point owner. -/
private theorem funCongrLeftSymmImage_integerPoints
    {α β : Type*} (e : α ≃ β) :
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm) ''
        Set.range (fun z : α → ℤ ↦ Int.cast ∘ z) =
      Set.range (fun z : β → ℤ ↦ Int.cast ∘ z) := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    refine ⟨fun b ↦ z (e.symm b), ?_⟩
    -- Reindex the integer witness coordinatewise along the equivalence.
    funext b
    simp
  · rintro ⟨z, rfl⟩
    refine ⟨fun a ↦ (z (e a) : ℝ), ?_, ?_⟩
    · refine ⟨fun a ↦ z (e a), ?_⟩
      funext a
      rfl
    · -- The inverse reindexing recovers the original integer-valued coordinate function.
      funext b
      simp

/-- Helper for Exercise 4.18: coordinate reindexing commutes with intersections of ambient
function-space subsets. -/
private theorem funCongrLeftSymmImage_inter
    {α β : Type*} (e : α ≃ β)
    (P Q : Set (α → ℝ)) :
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' (P ∩ Q) =
      (LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' P ∩
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' Q := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxP, hxQ⟩, rfl⟩
    exact ⟨⟨x, hxP, rfl⟩, ⟨x, hxQ, rfl⟩⟩
  · rintro ⟨⟨x, hxP, rfl⟩, ⟨x', hxQ, hImage⟩⟩
    -- Injectivity of the coordinate equivalence forces the two witnesses to agree.
    have hxx' : x = x' := by
      apply (LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective
      simpa using hImage.symm
    exact ⟨x, ⟨hxP, hxx' ▸ hxQ⟩, rfl⟩

/-- Helper for Exercise 4.18: transporting an integral `Fin`-indexed owner through the canonical
coordinate equivalence preserves integrality. -/
private theorem isIntegralFunCongrLeftSymmImage
    {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    {P : Set (α → ℝ)} (hP : is_integral P) :
    is_integral ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' P) := by
  rw [is_integral_iff] at hP ⊢
  calc
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' P =
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm) ''
          convexHull ℝ (P ∩ Set.range (fun z : α → ℤ ↦ Int.cast ∘ z)) := by
          exact congrArg (Set.image (LinearEquiv.funCongrLeft ℝ ℝ e.symm)) hP
    _ = convexHull ℝ
          ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) ''
            (P ∩ Set.range (fun z : α → ℤ ↦ Int.cast ∘ z))) := by
          -- Linear images commute with convex hulls.
          simpa using
            (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap.image_convexHull
              (P ∩ Set.range (fun z : α → ℤ ↦ Int.cast ∘ z))
    _ = convexHull ℝ
          ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' P ∩
            Set.range (fun z : β → ℤ ↦ Int.cast ∘ z)) := by
          -- The image of the integer owner is exactly the reindexed integer lattice.
          rw [funCongrLeftSymmImage_inter, funCongrLeftSymmImage_integerPoints]

/-- Each column adds the two endpoint coordinates, also after reindexing. -/
private lemma incidenceColumn418 (j : Fin (Nat.card G.edgeSet)) :
    ∃ a b : Fin (Nat.card V), ∀ y : Fin (Nat.card V) → ℝ,
      (y ᵥ* ((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
        (graphEdgeIncMatrix G ℚ)).map (Rat.castHom ℝ))) j = y a + y b := by
  let f := Finite.equivFin V
  let e : G.edgeSet := (Finite.equivFin G.edgeSet).symm j
  obtain ⟨a,b,hab⟩ : ∃ a b : V, (e : Sym2 V) = s(a,b) :=
    ⟨e.val.out.1, e.val.out.2, e.val.out_eq.symm⟩
  have hne : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp (hab ▸ e.property))
  refine ⟨f a, f b, fun y => ?_⟩
  rw [Matrix.vecMul, dotProduct]
  calc
    _ = ∑ t : V, y (f t) * ((graphEdgeIncMatrix G ℚ) t e : ℝ) := by
      symm
      refine Fintype.sum_equiv f _ _ ?_
      intro t
      rw [Matrix.map_apply, Matrix.reindex_apply]
      simp [e, f]
    _ = ∑ t : V, ((if t = a then y (f t) else 0) + (if t = b then y (f t) else 0)) := by
      apply Finset.sum_congr rfl
      intro t _
      have h : (e : Sym2 V) ∈ G.incidenceSet t ↔ t = a ∨ t = b := by
        rw [G.edge_mem_incidenceSet_iff, hab, Sym2.mem_iff]
      simp only [graphEdgeIncMatrix, Matrix.submatrix_apply, id_eq, SimpleGraph.incMatrix_apply', h]
      by_cases ha : t = a
      · subst t
        simp [hne]
      · by_cases hb : t = b <;> simp [ha, hb, hne.symm]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Round a dual optimum in both directions. If a column sum is integral, the sum
of the rounded multipliers at its endpoints is twice that column sum. Zero
multipliers stay zero, so the same primal maximizer certifies the new value. -/
private theorem integralValue418 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (k : Fin m → ℤ) (hb : ∀ i, b i = 2 * (k i : ℝ))
    (hA : ∀ j, ∃ a b, ∀ y : Fin m → ℝ, (y ᵥ* A) j = y a + y b)
    (c : Fin n → ℤ) (z : ℝ)
    (hz : IsGreatest (((Int.cast ∘ c) ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b}) z) :
    ∃ p : ℤ, z = p := by
  obtain ⟨x, hx, hval⟩ := hz.1
  change A *ᵥ x ≤ b at hx
  change (Int.cast ∘ c) ⬝ᵥ x = z at hval
  obtain ⟨y, hy, hyA, hyb⟩ := exists_nonneg_row_multiplier_of_valid_inequality
    A b (Int.cast ∘ c) z ⟨x,hx⟩ (fun w hw => hz.2 ⟨w, hw, rfl⟩)
  have hle : ∀ i ∈ Finset.univ, y i * (A *ᵥ x) i ≤ y i * b i :=
    fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy i)
  have heq : y ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ b := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    rw [Matrix.dotProduct_mulVec, hyA, hval]
    exact hyb
  let d : Fin m → ℤ := fun i => ⌊y i⌋ + ⌈y i⌉
  have hdA : (Int.cast ∘ d) ᵥ* A = (2 : ℝ) • (Int.cast ∘ c) := by
    funext j
    obtain ⟨a, b, h⟩ := hA j
    have hs : y a + y b = (c j : ℝ) := (h y).symm.trans (congrFun hyA j)
    have ht : y b = (c j : ℝ) + -y a := by linarith
    rw [h]
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, d, ht, Int.floor_intCast_add,
      Int.ceil_intCast_add, Int.floor_neg, Int.ceil_neg, Int.cast_add, Int.cast_neg]
    ring
  have hdb : (Int.cast ∘ d) ⬝ᵥ (A *ᵥ x) = (Int.cast ∘ d) ⬝ᵥ b := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : y i = 0
    · simp [d, h]
    · rw [mul_left_cancel₀ h ((Finset.sum_eq_sum_iff_of_le hle).mp heq i hi)]
  rw [Matrix.dotProduct_mulVec, hdA, smul_dotProduct, hval, smul_eq_mul] at hdb
  refine ⟨∑ i, d i * k i, mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_⟩
  rw [hdb, dotProduct, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb, Function.comp_apply, Int.cast_mul]
  ring

end FinitePresentation

/-- Exercise 4.18. Let `A_G` be the incidence matrix of a graph `G` and let `b` be a vector such
that `b / 2` is integral. Then `{x : A_G x ≤ b}` is an integral polyhedron. -/
theorem graph_edge_incidence_polyhedron_is_integral_of_halved_rhs_integral
    (b : V → ℚ)
    (hb : ∀ v, IsLocalization.IsInteger ℤ (b v / 2)) :
    is_integral (graph_edge_incidence_polyhedron G b) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let A : Matrix (Fin (Nat.card V)) (Fin (Nat.card G.edgeSet)) ℚ :=
    Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (graphEdgeIncMatrix G ℚ)
  let bFin : Fin (Nat.card V) → ℚ := fun i ↦ b ((Finite.equivFin V).symm i)
  let P : Set (Fin (Nat.card G.edgeSet) → ℝ) := rational_matrix_polyhedron A bFin
  have hP_rational : is_rational_polyhedron P := by
    -- The `Fin`-indexed presentation is already a rational matrix polyhedron by definition.
    rw [is_rational_polyhedron_iff]
    refine ⟨Nat.card V, A, bFin, ?_⟩
    simp [P, A, bFin, rational_matrix_polyhedron]
  have hIntegralP : is_integral P := by
    apply (rational_polyhedron_is_integral_iff_integral_linear_maxima_are_integer P hP_rational).2
    obtain ⟨k, hk⟩ := exists_even_integer_rhs b hb
    intro c z hz
    refine integralValue418 (A.map (Rat.castHom ℝ)) (fun i => (bFin i : ℝ))
      (fun i => k ((Finite.equivFin V).symm i)) ?_ (incidenceColumn418 G) c z hz
    intro i
    simp [bFin, hk]
  have hIntegralImage : is_integral (graphEdgeCoordinateReindex (G := G) '' P) := by
    -- The edge-coordinate equivalence preserves the integer-point owner.
    simpa [graphEdgeCoordinateReindex, P] using
      isIntegralFunCongrLeftSymmImage
        ((Finite.equivFin G.edgeSet).symm) hIntegralP
  have hImage :
      graph_edge_incidence_polyhedron G b = graphEdgeCoordinateReindex (G := G) '' P := by
    ext x
    constructor
    · intro hx
      refine ⟨graphEdgeCoordinates (G := G) x, ?_, ?_⟩
      · -- Reindex the native feasible point into the `Fin` presentation.
        have hx' :
            graphEdgeCoordinateReindex (G := G) (graphEdgeCoordinates (G := G) x) ∈
              graph_edge_incidence_polyhedron G b := by
          exact (graphEdgeCoordinateReindex_graphEdgeCoordinates (G := G) x).symm ▸ hx
        exact (graphEdgeCoordinateReindex_mem_incidencePresentation_iff (G := G) b).1 hx'
      · exact graphEdgeCoordinateReindex_graphEdgeCoordinates (G := G) x
    · rintro ⟨y, hy, rfl⟩
      exact (graphEdgeCoordinateReindex_mem_incidencePresentation_iff (G := G) b).2 hy
  -- Replace the native owner by the transported `Fin`-indexed presentation.
  rw [hImage]
  exact hIntegralImage

/-- If `b / 2` is integral coordinatewise, then the graph-incidence polyhedron is the convex hull
of its integral edge-coordinate points. -/
theorem graph_edge_incidence_polyhedron_eq_convexHull_integral_points_of_halved_rhs_integral
    (b : V → ℚ)
    (hb : ∀ v, IsLocalization.IsInteger ℤ (b v / 2)) :
    graph_edge_incidence_polyhedron G b =
      convexHull ℝ
        (graph_edge_incidence_polyhedron G b ∩
          Set.range (fun z : G.edgeSet → ℤ ↦ fun e ↦ (z e : ℝ))) := by
  -- This is exactly the defining expansion of `is_integral`.
  simpa [is_integral_iff] using
    graph_edge_incidence_polyhedron_is_integral_of_halved_rhs_integral (G := G) b hb

end Exercise418
