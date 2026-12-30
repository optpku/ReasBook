/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_11.ch4_sec4_11_theorem_4_60

open scoped Matrix IntegerVectorNotation

namespace Corollary42

variable {n : ℕ}

/-- A nonzero rational normal, a rational offset, validity and contact.
The orientation is chosen to put the polyhedron on the lower side. -/
def Supports (P H : Set (Fin n → ℝ)) : Prop :=
  ∃ a : Fin n → ℚ, ∃ b : ℚ, a ≠ 0 ∧
    H = {x | (fun j ↦ (a j : ℝ)) ⬝ᵥ x = (b : ℝ)} ∧
    (∀ x ∈ P, (fun j ↦ (a j : ℝ)) ⬝ᵥ x ≤ (b : ℝ)) ∧
    (P ∩ H).Nonempty

/-- The tight rational rows yield a rational multiplier for an integral normal.
Evaluating on a contact point proves that the offset is rational, even when
the chosen contact point is irrational and the optimal face has no vertex. -/
theorem rational_offset {P : Set (Fin n → ℝ)} (hP : is_rational_polyhedron P)
    (c : Fin n → ℤ) (z : ℝ) (hz : IsGreatest (((Int.cast ∘ c) ⬝ᵥ ·) '' P) z) :
    ∃ b : ℚ, (b : ℝ) = z := by
  obtain ⟨m,A,b,rfl⟩ := hP
  let v : Fin n → ℝ := Int.cast ∘ c
  let F := face_set (rational_matrix_polyhedron A b) v z
  obtain ⟨x,hx,hval⟩ := hz.1
  have hxF : x ∈ F := mem_face_set_iff.mpr ⟨hx,hval⟩
  obtain ⟨y,hypos,hyrow,hyval⟩ :=
    exists_nonneg_row_multiplier_of_attained_valid_rational_inequality A b v z
      (fun w hw ↦ hz.2 ⟨w,hw,rfl⟩) ⟨x,hxF⟩
  have hy : y ∈ rational_dual_feasible_region A c :=
    mem_rational_dual_feasible_region_iff.mpr ⟨hyrow,hypos⟩
  have hs := positive_dual_support_subset_activeRowIndices A b c F hy
    (fun _ hw ↦ (mem_face_set_iff.mp hw).1)
    (fun _ hw ↦ (mem_face_set_iff.mp hw).2.trans hyval.symm)
  obtain ⟨q,hq,_⟩ := exists_rat_nonnegative_solution_of_real_cast_feasible
    (RationalMatrixPolyhedron.activeRows A b F) (fun j ↦ (c j : ℚ))
    (restricted_real_solution_on_active_rows A b c F hy hs)
  let M := RationalMatrixPolyhedron.activeRows A b F
  have hr : (fun i ↦ (q i : ℝ)) ᵥ* Matrix.map M (Rat.castHom ℝ) = v := by
    funext j
    have he := congrArg (Rat.castHom ℝ) (congrFun hq j)
    simpa [v,M,Matrix.vecMul,dotProduct] using he
  refine ⟨q ⬝ᵥ (fun i ↦ b i.1), ?_⟩
  calc
    _ = (fun i ↦ (q i : ℝ)) ⬝ᵥ (fun i ↦ (b i.1 : ℝ)) := by simp [dotProduct]
    _ = v ⬝ᵥ x := by
      rw [← active_rows_mulVec_eq_face_rhs A b F hxF, Matrix.dotProduct_mulVec, hr]
    _ = z := hval

end Corollary42

/-- Corollary 4.2. The integral point is only required to lie on the
supporting hyperplane. In the reverse direction it need not lie in P. -/
theorem corollary_4_2 {n : ℕ} (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) :
    is_integral P ↔
      ∀ H, Corollary42.Supports P H → ∃ x ∈ H, x ∈ ℤ^n := by
  constructor
  · rintro hi H ⟨a,b,_,rfl,hvalid,x,hx,hax⟩
    obtain ⟨w,hw,he⟩ :=
      (rational_polyhedron_is_integral_iff_linear_maxima_attained_by_integral_points P hP).mp
        hi (fun j ↦ (a j : ℝ)) (b : ℝ)
        ⟨⟨x,hx,hax⟩,by rintro _ ⟨t,ht,rfl⟩; exact hvalid t ht⟩
    exact ⟨w,he,hw.2⟩
  · intro hh
    apply (rational_polyhedron_is_integral_iff_integral_linear_maxima_are_integer P hP).mpr
    intro c z hz
    obtain ⟨x,hx,hz'⟩ := hz.1
    by_cases hc : c = 0
    · exact ⟨0, by rw [← hz']; simp [hc,Function.comp_def]⟩
    obtain ⟨b,rfl⟩ := Corollary42.rational_offset hP c z hz
    let H := {w : Fin n → ℝ | (Int.cast ∘ c) ⬝ᵥ w = (b : ℝ)}
    have hs : Corollary42.Supports P H := by
      refine ⟨fun j ↦ (c j : ℚ),b,?_,?_,?_,x,hx,hz'⟩
      · intro eq
        apply hc
        funext j
        simpa using congrFun eq j
      · simp [H,Function.comp_def]
      · intro w hw
        simpa [Function.comp_def] using hz.2 ⟨w,hw,rfl⟩
    obtain ⟨w,hw,hi⟩ := hh H hs
    obtain ⟨u,hu⟩ := mem_integerVectors_iff.mp hi
    refine ⟨∑ j, c j * u j, ?_⟩
    change (Int.cast ∘ c) ⬝ᵥ w = (b : ℝ) at hw
    rw [← hw]
    simp [hu,dotProduct]
