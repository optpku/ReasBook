/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexList

/-! For a compact full-dimensional polyhedron every choice of origin
gives a spanning family of displacements to its rational vertices. -/

namespace FlatnessBits.VertexSpan
open VertexTest

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (u : Fin n → ℚ)
  (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
  (hc : IsCompact (rational_matrix_polyhedron A b))

include hi hc

theorem span :
    Submodule.span ℝ (Set.range fun y : {y // y ∈ VertexList.points A b} ↦
      realVec y.1 - realVec u) = ⊤ := by
  let S := Submodule.span ℝ (Set.range fun y : {y // y ∈ VertexList.points A b} ↦
    realVec y.1 - realVec u)
  let H := AffineSubspace.mk' (realVec u) S
  have he : Set.extremePoints ℝ (rational_matrix_polyhedron A b) ⊆ (H : Set _) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := VertexList.covers A b x hx
    exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩)
  have hall : rational_matrix_polyhedron A b ⊆ (H : Set _) := by
    rw [← closure_convexHull_extremePoints hc (OuterGeometry.convex_polyhedron A b)]
    exact closure_minimal (convexHull_min he H.convex) H.closed_of_finiteDimensional
  have ht : H = ⊤ := by
    apply top_unique
    rw [← (OuterGeometry.convex_polyhedron A b).interior_nonempty_iff_affineSpan_eq_top.mp hi]
    exact affineSpan_le.mpr hall
  change S = ⊤
  rw [← AffineSubspace.direction_mk' (realVec u) S, show AffineSubspace.mk' (realVec u) S = ⊤ from ht,
    AffineSubspace.direction_top]

theorem basis :
    ∃ v : Fin n → Fin n → ℚ, (∀ j, v j ∈ VertexList.points A b) ∧
      IsUnit (Matrix.of (fun i j ↦ v j i - u i)).det := by
  let S := Set.range (fun y : {y // y ∈ VertexList.points A b} ↦ realVec y.1 - realVec u)
  have hdim : Module.finrank ℝ ↥(Submodule.span ℝ S) = n := by
    rw [show Submodule.span ℝ S = ⊤ from span A b u hi hc]
    simp
  obtain ⟨g,hg,_,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let e := (Fin.castOrderIso hdim).toEquiv.symm
  choose v hv using fun j : Fin n ↦ hg (e j)
  refine ⟨fun j ↦ (v j).1, fun j ↦ (v j).2, ?_⟩
  let D := Matrix.of (fun i j ↦ (v j).1 i - u i)
  have hcol : (D.map (Rat.castHom ℝ)).col = g ∘ e := by
    funext j i
    change (((v j).1 i - u i : ℚ) : ℝ) = g (e j) i
    rw [Rat.cast_sub]
    exact congrFun (hv j) i
  have hunit : IsUnit (D.map (Rat.castHom ℝ)) :=
    Matrix.linearIndependent_cols_iff_isUnit.mp (by rw [hcol]; exact (linearIndependent_equiv e).2 hl)
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  apply isUnit_iff_ne_zero.mpr
  intro hzero
  apply hd
  change D.det = 0 at hzero
  exact (RingHom.map_det (Rat.castHom ℝ) D).symm.trans (by rw [hzero, map_zero])

end FlatnessBits.VertexSpan
