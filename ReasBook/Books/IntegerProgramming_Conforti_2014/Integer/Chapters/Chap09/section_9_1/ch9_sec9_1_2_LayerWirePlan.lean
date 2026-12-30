/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireLimit

namespace FlatnessBits.LayerWirePlan
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open DescentJobs (job jobs)
open FixedProjection (direction)
open LayerWireRoute

def Valid (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (xs : Bits) :=
  (xs = [] ∧ points A b = ∅) ∨ ∃ (c : Cut n) (j : ℤ),
    xs = frame (job c A b j) ∧
    IsCompact (rational_matrix_polyhedron (c.childA A) (c.childb A b j)) ∧
    LayerPartition.image c A b j = points A b

theorem valid (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (i : Fin m)
    (hi : scan A b = some i) : Valid A b (jobs A b (direction A i)) := by
  obtain ⟨_,h⟩ := FixedProjection.selected n
  obtain ⟨l,_,_,_,hd,he⟩ := h A b i hi
  let d := direction A i
  let c := makeCut d l l
  have hv : c.Valid A b := (ProjectedLayers.exact A b hc hd he).1
  have hu := LayerPartition.exact c A b hv
  change (⋃ j ∈ LayerSlices.allowed (makeCut d l l) (makeCut d l l).levels,
      LayerPartition.image c A b j) = points A b at hu
  rw [DescentSingle.levels d l] at hu
  rw [DescentSingle.jobs_eq d l A b he]
  cases hj : FixedLayer.level d l with
  | none => exact .inl ⟨rfl,by simpa [hj] using hu.symm⟩
  | some j =>
    refine .inr ⟨c,j,by simp [c],reduced_compact A b c.T (c.origin j) hv.2.1 hc,?_⟩
    simpa [hj] using hu

def prepare (n : ℕ) := route (LayerWireTask.prepare n) []

theorem prepared (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    interior (rational_matrix_polyhedron A b) = ∅ →
    ∃ y t, prepare n (system A b) = some (y,t) ∧ Valid A b y ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q,hq⟩ := LayerWireTask.prepared n
  obtain ⟨p,hp⟩ := LayerWireLimit.certified n (LayerWireTask.prepare n) [] q
  refine ⟨p,?_⟩
  intro m A b hc hi
  apply hp A b (Valid A b) hc hi
  · intro e
    exact .inl ⟨rfl,by ext x; simp [points,e]⟩
  · intro i h
    obtain ⟨t,ht,_,bt⟩ := hq A b hc (direction A i) (.inl ⟨i,h,rfl⟩)
    exact ⟨_,t,ht,valid A b hc i h,bt⟩

end FlatnessBits.LayerWirePlan
