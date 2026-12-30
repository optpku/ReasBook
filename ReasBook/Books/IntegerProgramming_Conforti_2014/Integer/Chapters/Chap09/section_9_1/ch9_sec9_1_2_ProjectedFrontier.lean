/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerFrontier

/-! One expansion of a compact system along a supplied flat direction.
The child words actually emitted by the projection stage are consumed by
compact descent. The resulting residuals represent all integer points. -/
namespace FlatnessBits.ProjectedFrontier
open Polynomial LiftPath BranchSearch
open FrontierFinish (amount region)
open ProjectionPolynomial (size)
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def run (d : Fin (n + 1) → ℤ) : Option (List (Residual (n + 1)) × ℕ) := do
  let (xs, t) ← EmitSystem.run ⟨m, n + 1, A, b⟩
  let (r, v) ← ProjectedLayers.run A b d xs
  let (rs, u) ← LayerFrontier.run r
  return (rs, t + v + u)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron U v),
    ∃ rs t, run U v d.1 = some (rs, t) ∧ LayerImages.ready rs ∧
      region rs = points U v ∧
      t + amount rs + rs.length ≤ p.eval (ProjectionPolynomial.size U v d.1) := by
  obtain ⟨p, hp⟩ := ProjectedLayers.certified n
  obtain ⟨q, hq⟩ := LayerFrontier.certified n
  refine ⟨30 * (5 * X + C (2 * (n + 1).size + 2)) + p + q.comp p, ?_⟩
  intro a U v hc d
  obtain ⟨t, ht, bt⟩ := EmitSystem.linear ⟨a, n + 1, U, v⟩
  obtain ⟨r, w, hw, hr, bw⟩ := hp U v hc d
  obtain ⟨rs, u, hu, hs, he, bu⟩ := hq U v r hr
  simp only [SystemReader.Input.encode] at ht bt
  refine ⟨rs, t + w + u, ?_, hs, he, ?_⟩
  · rw [run]
    refine feed ht ?_
    refine feed hw ?_
    exact feed hu rfl
  · have hx := bu.trans (evalMono q ((Nat.le_add_left _ _).trans bw))
    have hy := bt.trans (Nat.mul_le_mul_left _ (size_bounds U v).2)
    simp only [eval_add, eval_comp, eval_mul, eval_C, eval_X, eval_ofNat]
    have hz : rational_linear_system_encoding_size U v ≤ ProjectionPolynomial.size U v d.1 :=
      Nat.le_add_right _ _
    omega

end FlatnessBits.ProjectedFrontier
