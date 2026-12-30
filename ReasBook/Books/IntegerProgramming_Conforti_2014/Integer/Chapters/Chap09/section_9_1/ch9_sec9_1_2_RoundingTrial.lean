/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundingRange

namespace FlatnessBits.RoundingTrial
open Binary BitRoutine FieldOps GraphJoin FrameDet RationalGrid Polynomial TrialCover TrialScan
open FieldBranch (selected)
open MatrixCommit (copy_spec)
open scoped Matrix
attribute [local irreducible] TrialTransport.write TrialCheck.test
variable {m n : ℕ}

theorem exhausted (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (u : Point n) (z : Frame n) (xs : List (Data n))
    (hw : ¬ ∃ p ∈ xs, ExactRounding.check A b p.1 p.2 = true) :
    (scan xs).Emits (SimplexRows.packet u z (system A b)) [] := by
  induction xs with
  | nil => exact ⟨1,rfl⟩
  | cons p ps ih =>
    have he : ExactRounding.check A b p.1 p.2 = false :=
      Bool.eq_false_iff.mpr fun h => hw ⟨p,List.mem_cons_self,h⟩
    have ht := chain (dropped (SimplexScore.data u z) (system A b)) (TrialCheck.checked p.1 p.2 A b)
    rw [he] at ht
    rw [scan]
    refine chain (concat ht (copy_spec _)) (selected _ _ false (ih ?_))
    rintro ⟨q,hq,h⟩
    exact hw ⟨q,List.mem_cons_of_mem p hq,h⟩

/-- Every explicit cutoff is safe. An empty word signals an inconclusive trial.
The threshold depends only on the dimension, never on the number of rows. -/
theorem measured (n : ℕ) : ∃ k₀, ∀ k : ℕ, ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ y t, IndexedCode.compute (FixedRounding.routine n k) (system A b) = some (y,t) ∧
      (FrameRounding.Valid A b y ∨ (y = [] ∧ k < k₀)) ∧
      y.length < t ∧ t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨k₀,h₀⟩ := covered n
  refine ⟨k₀,?_⟩
  intro k
  obtain ⟨p,hp⟩ := (FixedRounding.routine n k).textbook n
  refine ⟨p,?_⟩
  intro m A b hi hc
  obtain ⟨u,z,hd,hn,hf⟩ := SimplexNormalize.emitted A b hi hc
  let U := A * FrameDet.matrix u z
  let v := b - A *ᵥ u
  by_cases hw : ∃ w ∈ candidates n k, ExactRounding.check U v w.1 w.2 = true
  · obtain ⟨w,he,hs⟩ := accepted U v u z hd _ hw
    obtain ⟨t,ht,hl,hb⟩ := hp A b _ (chain hf hs)
    exact ⟨answer u z w,t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],
      Or.inl (FrameRounding.transported A b _ u w.1 w.2 hd he),hl,hb⟩
  · have hlt : k < k₀ := lt_of_not_ge fun h => hw (RoundingRange.covers_mono h₀ h U v hn)
    obtain ⟨t,ht,hl,hb⟩ := hp A b [] (chain hf (exhausted U v u z _ hw))
    exact ⟨[],t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],Or.inr ⟨rfl,hlt⟩,hl,hb⟩

end FlatnessBits.RoundingTrial
