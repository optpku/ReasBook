/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerMaterial

namespace FlatnessBits.LayerFeedstock
open BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}
open ProjectedLayers (envelope payload)
open LayerBatch (expected)
open LayerShare (input read)
open DescentVolume (limit)

def capacity (n : ℕ) := LayerLimit.branches (n + 1) + 1
def reader (n : ℕ) := read n (capacity n)

theorem fields (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) :
    LayerShare.output (some (c,expected c A b c.levels)) =
      DescentShared.share (ResidualPath.rows c.D)
        ((LayerSlices.allowed c c.levels).map (DescentShared.pair c A b)) := by
  rw [LayerShare.output,LayerBatch.expected,List.map_map]
  rfl

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ r t, ProjectedLayers.run A b d (system A b) = some (r,t) ∧
      (reader n).Emits (input r) (DescentShared.raw A b d) ∧
      t + payload r ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := DirectionExtrema.certified n
  obtain ⟨q,hq⟩ := LayerBatch.certified n
  refine ⟨p + C (limit n + 1) * q.comp (envelope n),?_⟩
  intro m A b hc d hd
  obtain ⟨t,ht,bt⟩ := hp A b d
  unfold DirectionBits.input at ht
  rw [eval_add,eval_mul,eval_C,eval_comp]
  cases he : Projection.extrema A b d with
  | none =>
    rw [he] at ht
    refine ⟨none,t,?_,?_,?_⟩
    · simp only [ProjectedLayers.run,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    · rw [DescentShared.raw,he]
      exact LayerShare.missing _ _
    · rw [payload]; omega
  | some lu =>
    obtain ⟨l,u⟩ := lu
    rw [he] at ht
    let c := makeCut d l u
    obtain ⟨w,hw,bw⟩ := hq A b d l u
    have hn := DescentVolume.count A b hc d hd he
    have hl : (expected c A b c.levels).length ≤ capacity n := by
      rw [LayerBatch.expected,List.length_map]
      exact (List.length_filter_le _ _).trans (hn.trans
        (Nat.add_le_add_right (LayerLimit.majorant n) 1))
    refine ⟨some (c,expected c A b c.levels),t+w,?_,?_,?_⟩
    · simp only [ProjectedLayers.run,ht,Option.bind_eq_bind,Option.bind_some,hw,Option.pure_def,c]
    · have hwritten := LayerShare.written c _ (LayerUnpack.actual c A b c.levels) _ hl
      rw [fields] at hwritten
      rw [DescentShared.raw,he]
      exact hwritten
    · rw [payload, Nat.add_assoc t, ← Nat.add_assoc w]
      exact Nat.add_le_add bt (bw.trans (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
        (evalMono _ (ProjectedLayers.length A b d he))))

end FlatnessBits.LayerFeedstock
