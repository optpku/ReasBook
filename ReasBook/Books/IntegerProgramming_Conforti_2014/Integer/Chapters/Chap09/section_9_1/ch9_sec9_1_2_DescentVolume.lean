/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentMerge

namespace FlatnessBits.DescentVolume
open DescentJobs DescentSplice BranchSearch LayerSlices Binary Polynomial
open LayerBatch (record mass expected)
variable {m n : ℕ}

theorem entry (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (j : ℤ) :
    (frame (job c A b j)).length =
      8 * RestoreSize.matrixSize c.D + 8 * EncodingSize.integerVector (c.origin j) +
      2 * (system (c.childA A) (c.childb A b j)).length + 3 := by
  simp only [job, saved, SystemFrames.frame_length, List.length_append,
    ResidualPath.rows_length, RestoreSize.vector_bits]
  omega

theorem group (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (js : List ℤ) :
    (js.flatMap (frame ∘ job c A b)).length ≤
      js.length * (8 * RestoreSize.matrixSize c.D + 3) + 8 * mass (js.map (record c A b)) := by
  induction js with
  | nil => simp [mass]
  | cons j js ih =>
    rw [List.flatMap_cons, List.length_append, Function.comp_apply, entry, List.length_cons,
      Nat.succ_mul js.length, List.map_cons, LayerBatch.record, LayerBatch.mass]
    omega

theorem batch (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) :
    ((allowed c c.levels).flatMap (frame ∘ job c A b)).length ≤
      c.levels.length * (8 * RestoreSize.matrixSize c.T + 3) +
      8 * mass (expected c A b c.levels) := by
  refine (group c A b _).trans (Nat.add_le_add ?_ le_rfl)
  exact Nat.mul_le_mul (List.length_filter_le _ _)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (LayerImages.tail_size c)) le_rfl)

noncomputable def limit (n : ℕ) := ProjectedLayers.cap n + 1

theorem count (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : Fin (n+1) → ℤ) (hd : DescentControl.Eligible A b d)
    {l u : ℚ} (he : Projection.extrema A b d = some (l,u)) :
    (makeCut d l u).levels.length ≤ limit n := by
  rcases hd with ⟨i,hi,rfl⟩ | ⟨z,rfl⟩
  · obtain ⟨_,hs⟩ := FixedProjection.selected n
    obtain ⟨r,_,_,_,_,hr⟩ := hs A b i hi
    have eq : l = u := by rw [he] at hr; exact (Prod.mk.inj (Option.some.inj hr)).1.trans (Prod.mk.inj (Option.some.inj hr)).2.symm
    subst u
    have ht : ((Levels.levels l l).length : ℝ) ≤ 1 := by
      simpa using Levels.count (l := l) (u := l) (B := 0) (by simp) le_rfl
    have hh : (Levels.levels l l).length ≤ 1 := by exact_mod_cast ht
    exact hh.trans (Nat.le_add_left _ _)
  · have ht := (Projection.branch_count A b hc z he).trans (Nat.le_ceil _)
    have hh : (makeCut z.val l u).levels.length ≤ ProjectedLayers.cap n := by exact_mod_cast ht
    exact hh.trans (Nat.le_succ _)

end FlatnessBits.DescentVolume
