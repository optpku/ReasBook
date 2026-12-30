/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalCenter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoundedTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InnerTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OuterTest

/-! Theorem 9.7(2). Exact rational verification of both inclusions,
including rejection of empty, lower dimensional and unbounded systems. -/
open scoped Matrix
open FlatnessGeometry FlatnessSupport
namespace FlatnessBits.ExactRounding
open Columns

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Shape n) (a : Fin n → ℚ)

def check : Bool :=
  decide (C.det ≠ 0) && InnerTest.check A b (innerMatrix C) a &&
    BoundedTest.check A b && VertexTest.check A b C a

theorem check_iff : check A b C a = true ↔
    IsUnit C.det ∧ E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E C a := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ← isUnit_iff_ne_zero]
  constructor
  · rintro ⟨⟨⟨hc,hi⟩,hb⟩,ho⟩
    exact ⟨hc,(InnerTest.check_iff _ _ _ _ (innerMatrix_nonsingular hc)).mp hi,
      (VertexTest.check_iff A b C a (BoundedTest.sound A b hb)).mp ho⟩
  · rintro ⟨hc,hi,ho⟩
    have hk := (compact_E (a := a) hc).of_isClosed_subset
      (show IsClosed (rational_matrix_polyhedron A b) from isClosed_polyhedron_le_set_local _ _) ho
    have hn : (rational_matrix_polyhedron A b).Nonempty :=
      ⟨_,hi (center_mem_euclideanEllipsoid _ _)⟩
    exact ⟨⟨⟨hc,(InnerTest.check_iff _ _ _ _ (innerMatrix_nonsingular hc)).mpr hi⟩,
      BoundedTest.complete A b hn hk⟩,(VertexTest.check_iff A b C a hk).mpr ho⟩

theorem domain : (∃ C a, check A b C a = true) ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
    IsCompact (rational_matrix_polyhedron A b) := by
  constructor
  · rintro ⟨D,q,h⟩
    obtain ⟨hc,hi,ho⟩ := (check_iff A b D q).mp h
    refine ⟨?_,(compact_E hc).of_isClosed_subset (isClosed_polyhedron_le_set_local _ _) ho⟩
    let L := (innerMatrix D).map (Rat.castHom ℝ)
    let y := fun i ↦ (q i : ℝ)
    have ht : Continuous (fun x ↦ L *ᵥ (x - y)) := by
      apply continuous_pi
      intro i
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      fun_prop
    refine ⟨y, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_lt (continuous_euclideanNorm.comp ht) (continuous_const (y := (1 : ℝ)))).mem_nhds
        (show euclideanNorm (L *ᵥ (y - y)) < 1 by simp [euclideanNorm])) ?_)⟩
    intro x hx
    apply hi
    rw [mem_E]
    exact le_of_lt hx
  · rintro ⟨hi,hk⟩
    obtain ⟨D,q,hc,hin,hout⟩ := RationalCenter.rational_data
      (rationalMatrixPolyhedronConvexBody A b hi hk) hi
    exact ⟨D,q,(check_iff A b D q).mpr ⟨hc,hin,hout⟩⟩

def emit : Option Bits := if check A b C a then some (system (innerMatrix C) a) else none

theorem emit_iff (z : Bits) : emit A b C a = some z ↔
    IsUnit C.det ∧ E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E C a ∧ system (innerMatrix C) a = z := by
  simp [emit, check_iff, and_assoc]

end FlatnessBits.ExactRounding
