/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WidthCoordinate
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformWidth
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BranchTape

/-! Any flat direction meeting the textbook width bound has polynomial
encoding length. Remove the external direction length from the branch
budget. This argument bounds the data, not the work of choosing it. -/
namespace FlatnessBits.DirectionCharge
open Polynomial LiftPath
variable {m n : ℕ}

theorem dimension (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    n ≤ rational_linear_system_encoding_size A b := by
  cases m with
  | zero =>
    by_contra! hn
    let i : Fin n := ⟨0, by omega⟩
    have h := (hc.image (continuous_apply i)).bddAbove
    apply (not_bddAbove_univ : ¬ BddAbove (Set.univ : Set ℝ))
    apply h.mono
    intro x _
    exact ⟨fun _ ↦ x, fun j ↦ Fin.elim0 j, rfl⟩
  | succ m =>
    unfold rational_linear_system_encoding_size rational_matrix_encoding_size
    rw [Fin.sum_univ_succ]
    have := vector_size_ge (A 0)
    omega

theorem uniform : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b),
      EncodingSize.integerVector d.1 ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q, hq⟩ := UniformWidth.uniform
  refine ⟨q.comp (X + X), ?_⟩
  intro m n A b hi hc d
  rw [eval_comp, eval_add, eval_X]
  exact (hq A b d.1 (WidthCoordinate.bound A b hi hc d)).trans
    (evalMono _ (Nat.add_le_add_right (dimension A b hc) _))

theorem local_cost (k : ℕ) : ∃ p : Polynomial ℕ, ∀ (r : Residual k),
    r.ready → 0 < r.s.n →
    ∀ (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
      {y t}, BranchStep.run r d.1 = some (y, t) →
    t + BranchStep.payload y + EncodingSize.integerVector d.1 ≤ p.eval r.costSize := by
  obtain ⟨p, hp⟩ := uniform
  obtain ⟨q, hq⟩ := BranchStep.certified k
  refine ⟨q.comp (X + p) + p, ?_⟩
  intro r hr hn d y t ht
  have hd := (hp r.s.A r.s.b hr.2.1 hr.1 d).trans (evalMono p
    (show rational_linear_system_encoding_size r.s.A r.s.b ≤ r.costSize by
      unfold Residual.costSize; omega))
  obtain ⟨a, u, he, _, hb⟩ := hq r hr.1 hn d
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans ht))
  rw [eval_add, eval_comp, eval_add, eval_X]
  exact Nat.add_le_add (hb.trans (evalMono q (Nat.add_le_add_left hd _))) hd

end FlatnessBits.DirectionCharge
