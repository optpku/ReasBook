/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_remark_7_25.Geometry

/-! Family form of the point and ray bound in Remark 7.25. -/
namespace Remark725
open EncodingSize EllipsoidCut EllipsoidCut.Grid EllipsoidCut.Grid.Truncate
open FixedQuery (realVec)
open scoped Matrix Pointwise

variable {n k t m H : ℕ} {v : Fin k → Vec n} {r : Fin t → Vec n}

/-- Two bounded sections suffice, even if the original polyhedron has no vertices. -/
lemma from_sections {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    (hs : Sufficient (rational_matrix_polyhedron A b) H)
    (hv : region (rational_matrix_polyhedron A b) H =
      convexHull ℝ (Set.range fun i => realVec (v i)))
    (hr : region (directions (rational_matrix_polyhedron A b)) 0 =
      convexHull ℝ (Set.range fun i => realVec (r i))) :
    rational_matrix_polyhedron A b = hull v r := by
  apply Set.Subset.antisymm
  · intro x hx
    refine of_all_valid fun a β h => hs a β ?_ ?_ x hx
    · rw [hv]
      exact fun _ hz => convex_valid h.1 hz
    · rw [hr]
      exact fun _ hz => convex_valid h.2 hz
  · intro x hx
    refine (mem_rational_matrix_polyhedron _ _ _).mpr fun i => ?_
    apply member_valid (a:=realVec (A i)) (b:=(b i:ℝ)) _ hx
    constructor
    · intro j
      have hj : realVec (v j) ∈ region (rational_matrix_polyhedron A b) H := by
        rw [hv]
        exact subset_convexHull ℝ _ ⟨j,rfl⟩
      exact (mem_rational_matrix_polyhedron _ _ _).mp hj.1 i
    · intro j
      have hj : realVec (r j) ∈ region (directions (rational_matrix_polyhedron A b)) 0 := by
        rw [hr]
        exact subset_convexHull ℝ _ ⟨j,rfl⟩
      rw [directions_eq hne] at hj
      have h : realVec (A i) ⬝ᵥ realVec (r j) ≤ ((0:ℚ):ℝ) :=
        (mem_rational_matrix_polyhedron _ _ _).mp hj.1 i
      rwa [Rat.cast_zero] at h

variable {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

def Short (len dim : ι → ℕ) (P : ∀ i, Set (V (dim i))) : Prop :=
  ∃ π : Polynomial ℕ, ∀ i, ∃ k t : ℕ, ∃ v : Fin k → Vec (dim i), ∃ r : Fin t → Vec (dim i),
    P i = hull v r ∧ (∀ j, rationalVector (v j) ≤ π.eval (len i)) ∧
      ∀ j, rationalVector (r j) ≤ π.eval (len i)

/-- Restrict to nonempty members only for the computation of recession cones.
The two polynomials are combined before selecting any member of the original family. -/
theorem short_of_well_described (h : IsWellDescribedFamily len dim P) : Short len dim P := by
  obtain ⟨K,e,hs⟩ := family_radius h
  have hl : Rate len len := Rate.small fun _ => le_rfl
  obtain ⟨π,hπ⟩ := family_generators (region_family h (hl.maj K e))
  obtain ⟨p,hp⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  let J := {i // (P i).Nonempty}
  have hJ : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨p,fun j => hp j.val⟩
  obtain ⟨σ,hσ⟩ := family_generators (region_family (cone_family hJ (fun j => j.property))
    (Rate.const _ 0))
  refine ⟨π+σ,fun i => ?_⟩
  rcases (P i).eq_empty_or_nonempty with he|hne
  · refine ⟨0,0,Fin.elim0,Fin.elim0,?_,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    simp [hull,he]
  obtain ⟨k,v,hv,wv,_⟩ := hπ i (Truncate.bounded _ _)
  obtain ⟨t,r,hr,wr,_⟩ := hσ ⟨i,hne⟩ (Truncate.bounded _ _)
  refine ⟨k,t,v,r,?_,fun j => ?_,fun j => ?_⟩
  · obtain ⟨_,m,A,b,he,_⟩ := hp i
    have hi := hs i
    change region (directions (P i)) 0 = _ at hr
    rw [he] at hne hi hv hr ⊢
    exact from_sections hne hi hv hr
  · rw [Polynomial.eval_add]
    exact (wv j).trans (Nat.le_add_right _ _)
  · rw [Polynomial.eval_add]
    exact (wr j).trans (Nat.le_add_left _ _)

end Remark725
