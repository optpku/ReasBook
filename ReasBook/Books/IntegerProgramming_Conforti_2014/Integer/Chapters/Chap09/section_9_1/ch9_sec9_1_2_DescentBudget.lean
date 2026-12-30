/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentVolume

namespace FlatnessBits.DescentBudget
open DescentJobs DescentSplice BranchSearch LayerSlices Binary Polynomial
open LayerBatch (record mass expected)
variable {m n : ℕ}
open DescentVolume
open ProjectionPolynomial (size)
open ProjectedLayers (envelope)

def write : ProjectedLayers.Result n → Bits
  | none => []
  | some (c,ys) => ys.flatMap fun y => frame (frame (saved c.D y.2.1) ++ y.2.2)

theorem serial (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) :
    write (some (c,expected c A b c.levels)) =
      (allowed c c.levels).flatMap (frame ∘ job c A b) := by
  rw [write,LayerBatch.expected,List.flatMap_map]
  rfl

/-- Includes the actual projection and layer arithmetic subtotal, plus the
length of the complete framed output. Serialization work is separate. -/
theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, DescentControl.Eligible A b d →
    ∃ r t, ProjectedLayers.run A b d (system A b) = some (r,t) ∧
      write r = jobs A b d ∧ t + (jobs A b d).length ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := DirectionExtrema.certified n
  obtain ⟨q,hq⟩ := LayerBatch.certified n
  let z := C (limit n + 1) * q.comp (envelope n)
  refine ⟨p + z + C (limit n) * (8*z+3) + 8*z, ?_⟩
  intro m A b hc d hd
  obtain ⟨t,ht,bt⟩ := hp A b d
  unfold DirectionBits.input at ht
  simp only [eval_add,eval_mul,eval_C,eval_ofNat]
  cases he : Projection.extrema A b d with
  | none =>
    rw [he] at ht
    refine ⟨none,t,?_,?_,?_⟩
    · simp only [ProjectedLayers.run,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    · rw [jobs,he]; rfl
    · rw [jobs,he]; simp only [List.length_nil]; omega
  | some pair =>
    obtain ⟨l,u⟩ := pair
    rw [he] at ht
    let c := makeCut d l u
    obtain ⟨w,hw,bw⟩ := hq A b d l u
    have hn := DescentVolume.count A b hc d hd he
    have hb : w + RestoreSize.matrixSize c.T + mass (expected c A b c.levels) ≤
        z.eval (size A b d) := by
      simp only [z,eval_mul,eval_C,eval_comp]
      exact bw.trans (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
        (evalMono _ (ProjectedLayers.length A b d he)))
    have hh := (batch c A b).trans (Nat.add_le_add
      (Nat.mul_le_mul hn (Nat.add_le_add (Nat.mul_le_mul_left 8
        (show RestoreSize.matrixSize c.T ≤ z.eval (size A b d) by omega)) le_rfl))
      (Nat.mul_le_mul_left 8 (show mass (expected c A b c.levels) ≤ z.eval (size A b d) by omega)))
    refine ⟨some (c,expected c A b c.levels),t+w,?_,?_,?_⟩
    · simp only [ProjectedLayers.run,ht,Option.bind_eq_bind,Option.bind_some,hw,Option.pure_def,c]
    · rw [jobs,he]; exact serial c A b
    · rw [jobs,he]
      exact (Nat.add_le_add (Nat.add_le_add bt (show w ≤ z.eval (size A b d) by omega))
        hh).trans (by rw [← Nat.add_assoc])

end FlatnessBits.DescentBudget
