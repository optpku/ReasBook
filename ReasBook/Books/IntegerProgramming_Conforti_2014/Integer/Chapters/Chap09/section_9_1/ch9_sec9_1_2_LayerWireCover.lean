/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireLine

namespace FlatnessBits.LayerWireCover
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open DescentJobs (job jobs)
open LayerSlices (allowed)

def Cover (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) (xs : Bits) :=
  (xs = [] ∧ points A b = ∅) ∨ ∃ (c : Cut n),
    c.d = d ∧ c.Valid A b ∧
    xs = (allowed c c.levels).flatMap (frame ∘ job c A b) ∧
    (allowed c c.levels).Nodup ∧
    (allowed c c.levels).length ≤ DescentVolume.limit n ∧
    (∀ j ∈ allowed c c.levels,
      IsCompact (rational_matrix_polyhedron (c.childA A) (c.childb A b j))) ∧
    (⋃ j ∈ allowed c c.levels, LayerPartition.image c A b j) = points A b ∧
    ∀ z ∈ points A b, ∃! q : ℤ × (Fin n → ℤ),
      q.1 ∈ allowed c c.levels ∧ q.2 ∈ points (c.childA A) (c.childb A b q.1) ∧
      restore c.D (c.origin q.1) q.2 = z

theorem covered (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : Fin (n+1) → ℤ) (hd : Eligible A b d) : Cover A b d (jobs A b d) := by
  cases he : Projection.extrema A b d with
  | none =>
    have hs := Projection.extrema_spec A b d hc
    rw [he] at hs
    have e : rational_matrix_polyhedron A b = ∅ := hs
    exact .inl ⟨by simp [jobs,he],by ext z; simp [points,e]⟩
  | some pair =>
    obtain ⟨l,u⟩ := pair
    let c := makeCut d l u
    have hn : d ≠ 0 := by
      rcases hd with ⟨i,h,rfl⟩ | ⟨z,rfl⟩
      · obtain ⟨_,hs⟩ := FixedProjection.selected n
        obtain ⟨_,_,_,_,h',_⟩ := hs A b i h
        exact h'
      · exact z.2.1
    have hv : c.Valid A b := (ProjectedLayers.exact A b hc hn he).1
    exact .inr ⟨c,rfl,hv,by rw [jobs,he],(LayerSlices.nodup c).filter _,
      (List.length_filter_le _ _).trans (DescentVolume.count A b hc d hd he),
      fun j _ => reduced_compact A b c.T (c.origin j) hv.2.1 hc,
      LayerPartition.exact c A b hv,fun _ hz => LayerPartition.unique c A b hv hz⟩

theorem prepared (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ y t, LayerWireTask.prepare n (DirectionBits.input A b d) = some (y,t) ∧
      Cover A b d y ∧ y.length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := LayerWireTask.prepared n
  refine ⟨p,?_⟩
  intro m A b hc d hd
  obtain ⟨t,ht,h,bnd⟩ := hp A b hc d hd
  exact ⟨_,t,ht,covered A b hc d hd,h,bnd⟩

end FlatnessBits.LayerWireCover
