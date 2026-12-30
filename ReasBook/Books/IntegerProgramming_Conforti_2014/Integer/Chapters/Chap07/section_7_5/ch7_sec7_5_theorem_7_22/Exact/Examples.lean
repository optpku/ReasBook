/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Exact.Theorem

/-! Two missing cases of the printed algorithm and the low-dimensional tests.
All examples are rational systems. -/
noncomputable section
namespace Exact722
open EllipsoidCut MeasureTheory Matrix
open scoped Matrix

theorem covering_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (∃ E : Body n, IsValidEllipsoidInitialization A b E.state) ↔
      Bornology.IsBounded (rational_matrix_polyhedron A b) := by
  constructor
  · rintro ⟨E,hE⟩
    exact E.compact.isBounded.subset hE
  · intro h
    obtain ⟨c,hc⟩ := Input.prepare
    exact ⟨_,(hc ⟨m,n,A,b⟩).bounded h⟩

theorem no_initialization :
    ¬ ∃ E : Body 1, IsValidEllipsoidInitialization
      (0 : Matrix (Fin 0) (Fin 1) ℚ) 0 E.state := by
  rintro ⟨E,hE⟩
  let y : V 1 := fun _ => 2
  let x := E.A⁻¹ *ᵥ (y-E.q)
  have hx : x ∈ E.carrier := hE ((mem_rational_matrix_polyhedron _ _ x).mpr fun i => Fin.elim0 i)
  have h := coord hx 0
  unfold x at h
  rw [E.onto] at h
  norm_num [y] at h

def pointA : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]
def pointB : Fin 2 → ℚ := ![-1,1]

lemma point_eq : rational_matrix_polyhedron pointA pointB = {fun _ => -1} := by
  ext x
  rw [mem_rational_matrix_polyhedron,Set.mem_singleton_iff,funext_iff]
  change (∀ i, (pointA.map (Rat.castHom ℝ)) i ⬝ᵥ x ≤ (pointB i:ℝ)) ↔ _
  simp [pointA,pointB,Fin.forall_fin_two,Fin.forall_fin_one,dotProduct]
  constructor
  · intro h
    linarith
  · intro h
    simp [h]

theorem tangent :
    let E := start 1 0
    let a := row pointA 0
    let b : ℝ := pointB 0
    IsValidEllipsoidInitialization pointA pointB E.state ∧
    b < a ⬝ᵥ E.center ∧
    cut E a b = rational_matrix_polyhedron pointA pointB ∧
    ¬ ∃ F, Minimum (cut E a b) F := by
  dsimp only
  have he : cut (start 1 0) (row pointA 0) (pointB 0) = rational_matrix_polyhedron pointA pointB := by
    rw [point_eq]
    ext x
    rw [cut,start_eq,Set.mem_inter_iff,Set.mem_singleton_iff,funext_iff]
    simp [row,pointA,pointB,ball,Fin.forall_fin_one,dotProduct]
    constructor
    · intro h
      nlinarith
    · intro h
      norm_num [h]
  refine ⟨?_,?_,he,?_⟩
  · intro x hx
    rw [← he] at hx
    exact hx.1
  · norm_num [pointB,Body.center,start]
  · rw [he,point_eq]
    apply no_minimum (a:=fun _ : Fin 1 => (1:ℝ)) (b:=-1)
    · intro h
      have := congrFun h 0
      norm_num at this
    · rintro _ rfl
      simp [dotProduct]

theorem empty_cut :
    let A : Matrix (Fin 1) (Fin 1) ℚ := 0
    let b : Fin 1 → ℚ := fun _ => -1
    let E := start 1 0
    let S := cut E (row A 0) (b 0)
    IsValidEllipsoidInitialization A b E.state ∧ (b 0 : ℝ) < row A 0 ⬝ᵥ E.center ∧
    S = ∅ ∧ ¬ ∃ F, Minimum S F := by
  intro A b E S
  have h : S = ∅ := by
    ext x
    simp [S,cut,row,A,b,dotProduct]
  refine ⟨?_,by norm_num [row,A,b,dotProduct],h,?_⟩
  · intro x hx
    have hu := (mem_rational_matrix_polyhedron _ _ x).mp hx 0
    norm_num [A,b,mulVec,dotProduct] at hu
  · rw [h]
    exact no_minimum (a:=fun _ : Fin 1 => (1:ℝ)) (b:=0)
      (fun he => by have := congrFun he 0; norm_num at this) (by simp)

theorem dimension_zero {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℚ) (b : Fin m → ℚ)
    (p : Policy A b) (E : Body 0) (k : ℕ) :
    (run p (k+1) E).1.IsCorrect A b ∧ (run p (k+1) E).2 = 1 := by
  have he : rational_matrix_polyhedron A b ⊆ E.carrier := by
    intro x _
    change E.eval x ⬝ᵥ E.eval x ≤ 1
    simp [dotProduct]
  rw [run]
  cases p E with
  | found h => exact ⟨h,rfl⟩
  | flat i hv hg =>
    exact ⟨EllipsoidAlgorithmStep.emptyInterior_isCorrect A b E.state ⟨i,hv,hg⟩ he,rfl⟩
  | next i hv full F _ =>
    obtain ⟨x,hx⟩ := full.mono interior_subset
    have hl : row A i ⬝ᵥ x ≤ (b i:ℝ) := hx.2
    rw [Subsingleton.elim x E.center] at hl
    exact (not_lt_of_ge hl hv).elim

end Exact722
