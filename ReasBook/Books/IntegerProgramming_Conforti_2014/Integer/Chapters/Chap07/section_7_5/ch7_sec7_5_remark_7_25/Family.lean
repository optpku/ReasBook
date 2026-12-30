/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_remark_7_25.Forward
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_remark_7_25.Reverse

/-! Remark 7.25, with the input-length convention of Definition 7.24.
No restriction is placed on the number of rows, points or rays. -/
open EncodingSize EllipsoidCut
open scoped Pointwise

variable {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

namespace Remark725

/-- The reverse encoding implication holds even without a dimension convention. -/
theorem uniform_coefficients (h : Short len dim P) :
    ∃ π : Polynomial ℕ, ∀ i, ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin (dim i)) ℚ,
      ∃ b : Fin m → ℚ, P i = rational_matrix_polyhedron A b ∧
        (∀ j l, rational (A j l) ≤ π.eval (len i)) ∧ ∀ j, rational (b j) ≤ π.eval (len i) := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨π,hπ⟩ := short_entries
  refine ⟨π.comp σ,fun i => ?_⟩
  obtain ⟨k,t,v,r,e,hv,hr⟩ := hσ i
  rw [e,Polynomial.eval_comp]
  exact hπ v r hv hr

theorem family_iff :
    IsWellDescribedFamily len dim P ↔ (∀ i, dim i ≤ len i) ∧ Short len dim P := by
  constructor
  · intro h
    obtain ⟨_,hp⟩ := (isWellDescribedFamily_iff _ _ _).mp h
    exact ⟨fun i => (hp i).1,short_of_well_described h⟩
  · rintro ⟨hd,h⟩
    obtain ⟨π,hπ⟩ := uniform_coefficients h
    exact (isWellDescribedFamily_iff _ _ _).mpr ⟨π,fun i => ⟨hd i,hπ i⟩⟩

/-- A nonempty family of singletons refutes the reading which drops
the length convention on the right while retaining Definition 7.24 on the left. -/
theorem dimension_counterexample :
    Short (fun i : ℕ => i+1) (fun i => i+2) (fun _ => {0}) ∧
    ¬ IsWellDescribedFamily (fun i : ℕ => i+1) (fun i => i+2) (fun _ => {0}) := by
  constructor
  · refine ⟨(Polynomial.X+1)*2,fun i => ⟨1,0,fun _ => 0,Fin.elim0,?_,fun _ => ?_,
      fun j => Fin.elim0 j⟩⟩
    · have hc : finitely_generated_cone
          (fun j : Fin 0 => FixedQuery.realVec (Fin.elim0 j : Vec (i+2))) = {0} := by
        ext x
        simp
      rw [hull,hc]
      simp
      ext
      simp [FixedQuery.realVec]
    · simp only [rationalVector_eq_sum,Pi.zero_apply,show rational 0 = 2 by decide,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
        Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,Polynomial.eval_X,
        Polynomial.eval_one]
      omega
  · intro h
    have := (family_iff.mp h).1 0
    exact (by decide : ¬ (0+2 ≤ 0+1)) this

end Remark725

/-- Remark 7.25 for an arbitrary family. The dimension bound is the one
from Definition 7.24. In both directions a single polynomial precedes
the choice of family member and its presentation. -/
theorem isWellDescribedFamily_iff_exists_uniform_rational_vrepresentation
    (len dim : ι → ℕ) (P : ∀ i, Set (Fin (dim i) → ℝ)) :
    IsWellDescribedFamily len dim P ↔
      ∃ π : Polynomial ℕ, ∀ i, dim i ≤ len i ∧
        ∃ k t : ℕ, ∃ vertices : Fin k → Fin (dim i) → ℚ, ∃ rays : Fin t → Fin (dim i) → ℚ,
          P i = convexHull ℝ (Set.range fun j l => (vertices j l : ℝ)) +
            finitely_generated_cone (fun j l => (rays j l : ℝ)) ∧
          (∀ j, rationalVector (vertices j) ≤ π.eval (len i)) ∧
          ∀ j, rationalVector (rays j) ≤ π.eval (len i) := by
  rw [Remark725.family_iff]
  constructor
  · rintro ⟨hd,π,hπ⟩
    exact ⟨π,fun i => ⟨hd i,hπ i⟩⟩
  · rintro ⟨π,hπ⟩
    exact ⟨fun i => (hπ i).1,π,fun i => (hπ i).2⟩

namespace Remark725

/-- All finite systems, indexed by their data and any common upper
bound on their entry sizes. There is no limit on the row count. -/
private structure SystemData where
  n : ℕ
  m : ℕ
  L : ℕ
  A : Matrix (Fin m) (Fin n) ℚ
  b : Fin m → ℚ
  ha : ∀ i j, rational (A i j) ≤ L
  hb : ∀ i, rational (b i) ≤ L

/-- A single conversion polynomial works even before fixing a family.
Apply the forward implication to the family of all rational systems. -/
theorem uniform_generators :
    ∃ π : Polynomial ℕ, ∀ {n m L : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (∀ i j, rational (A i j) ≤ L) → (∀ i, rational (b i) ≤ L) →
      ∃ k t : ℕ, ∃ v : Fin k → Vec n, ∃ r : Fin t → Vec n,
        rational_matrix_polyhedron A b = hull v r ∧
        (∀ i, rationalVector (v i) ≤ π.eval (n+L)) ∧
        ∀ i, rationalVector (r i) ≤ π.eval (n+L) := by
  have h : IsWellDescribedFamily (fun d : SystemData => d.n+d.L) SystemData.n
      (fun d => rational_matrix_polyhedron d.A d.b) := by
    refine (isWellDescribedFamily_iff _ _ _).mpr ⟨Polynomial.X,fun d =>
      ⟨Nat.le_add_right _ _,d.m,d.A,d.b,rfl,fun i j => ?_,fun i => ?_⟩⟩
    · rw [Polynomial.eval_X]
      exact (d.ha i j).trans (Nat.le_add_left _ _)
    · rw [Polynomial.eval_X]
      exact (d.hb i).trans (Nat.le_add_left _ _)
  obtain ⟨π,hπ⟩ := short_of_well_described h
  exact ⟨π,fun {n m L} A b ha hb => hπ ⟨n,m,L,A,b,ha,hb⟩⟩

end Remark725
