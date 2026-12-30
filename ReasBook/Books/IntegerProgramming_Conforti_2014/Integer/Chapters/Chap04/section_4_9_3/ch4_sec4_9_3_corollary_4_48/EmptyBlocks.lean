/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_9_3.ch4_sec4_9_3_corollary_4_48

open scoped Pointwise Matrix

namespace BalasIntegralLift

/-- Delete exactly the empty blocks before forming (4.35). This also covers
the empty union, for which the remaining weight sum cannot equal one. -/
theorem projection_after_deletion
    {n k t : ℕ} (m : Fin k → ℕ)
    (A : ∀ i, Matrix (Fin (m i)) (Fin n) ℚ) (b : ∀ i, Fin (m i) → ℚ)
    (r : Fin t → Fin n → ℤ)
    (hp : ∀ i, (rational_matrix_polyhedron (A i) (b i)).IsRationalPolytope) :
    ∃ q : ℕ, ∃ e : Fin q ↪ Fin k,
      (∀ i, i ∈ Set.range e ↔ (rational_matrix_polyhedron (A i) (b i)).Nonempty) ∧
      convexHull ℝ ((⋃ i, rational_matrix_polyhedron (A i) (b i)) + integral_intcone r) =
        Prod.fst '' polyhedron (fun j => m (e j)) (fun j => A (e j)) (fun j => b (e j)) r := by
  classical
  let P := fun i => rational_matrix_polyhedron (A i) (b i)
  let T := {i : Fin k // (P i).Nonempty}
  let u := (Fintype.equivFin T).symm
  let e : Fin (Fintype.card T) ↪ Fin k := ⟨fun j => (u j).val,
    fun _ _ h => u.injective (Subtype.ext h)⟩
  have keep (i : Fin k) : i ∈ Set.range e ↔ (P i).Nonempty := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (u j).property
    intro h
    obtain ⟨j,hj⟩ := u.surjective ⟨i,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  have same : (⋃ i, P i) = ⋃ j, P (e j) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := (keep i).mpr ⟨x,hi⟩
      exact ⟨j,hi⟩
    · rintro ⟨j,hj⟩
      exact ⟨e j,hj⟩
  refine ⟨_,e,keep,?_⟩
  change convexHull ℝ ((⋃ i, P i) + integral_intcone r) = _
  rw [same]
  exact convexHull_eq_x_projection (fun j => m (e j)) (fun j => A (e j))
    (fun j => b (e j)) r (fun j => hp (e j)) (fun j => (u j).property)

namespace Empty448

def A (i : Fin 2) : Matrix (Fin 2) (Fin 1) ℚ :=
  if i = 0 then !![1; -1] else 0

def b (i : Fin 2) : Fin 2 → ℚ := if i = 0 then 0 else ![-1,0]

abbrev P (i : Fin 2) := rational_matrix_polyhedron (A i) (b i)

theorem first : P 0 = {0} := by
  ext x
  rw [P,mem_rational_matrix_polyhedron,Set.mem_singleton_iff]
  simp [Pi.le_def,Fin.forall_fin_succ,A,b,Matrix.mulVec,dotProduct]
  constructor
  · intro h
    ext j
    fin_cases j
    simp
    linarith
  · rintro rfl
    simp

theorem second : P 1 = ∅ := by
  ext x
  rw [P,mem_rational_matrix_polyhedron]
  norm_num [Pi.le_def,Fin.forall_fin_succ,A,b,Matrix.mulVec,dotProduct]

theorem polytopes (i : Fin 2) : (P i).IsRationalPolytope := by
  fin_cases i
  · refine ⟨1,0,?_⟩
    simp [first]
    rfl
  · refine ⟨0,0,?_⟩
    simp [second]

theorem original : convexHull ℝ ((⋃ i, P i) + integral_intcone (0 : Fin 0 → Fin 1 → ℤ)) =
    {0} := by
  have hc : integral_intcone (0 : Fin 0 → Fin 1 → ℤ) = {0} := by
    ext x
    simp [integral_intcone]
  have hu : (⋃ i, P i) = {0} := by
    ext x
    simp [Set.mem_iUnion,Fin.exists_fin_two,first,second]
  rw [hu,hc,Set.singleton_add_singleton,zero_add,convexHull_singleton]

theorem projected : Prod.fst '' polyhedron (fun _ : Fin 2 => 2) A b
    (0 : Fin 0 → Fin 1 → ℤ) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine ⟨(x,![0,x],![1,0],0),?_,rfl⟩
  rw [mem_polyhedron_iff]
  simp [Fin.forall_fin_succ,Fin.sum_univ_two,Pi.le_def,A,b,Matrix.mulVec,dotProduct]

theorem counterexample :
    (∀ i, (P i).IsRationalPolytope) ∧
    convexHull ℝ ((⋃ i, P i) + integral_intcone (0 : Fin 0 → Fin 1 → ℤ)) ≠
      Prod.fst '' polyhedron (fun _ : Fin 2 => 2) A b (0 : Fin 0 → Fin 1 → ℤ) := by
  refine ⟨polytopes,?_⟩
  rw [original,projected]
  intro h
  have hx : (1 : Fin 1 → ℝ) ∈ ({0} : Set (Fin 1 → ℝ)) := h.symm ▸ Set.mem_univ _
  simp at hx

end Empty448
end BalasIntegralLift
