/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedPeak

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
open BallSpace BallGain BallBox Columns FlatnessSupport
open Polynomial AxisCost
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

attribute [local irreducible] BallObjective.oracle

theorem point_count_uniform (hc : IsCompact (rational_matrix_polyhedron A b)) :
    (points A b (inputBits A b)).length ≤
      queryPolynomial.eval (rational_linear_system_encoding_size A b) := by
  rw [points_count,← query_count A b]
  exact uniform_queries A b hc

/-- All separating-plane calls, including packet lengths. The polynomial
uses only the original system length. This excludes building the trajectory,
selecting the winner and encoding its inverse. -/
theorem replay_uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    let xs := points U v (inputBits U v)
    let L := rational_linear_system_encoding_size U v
    FrameRounding.Valid U v (compute U v) ∧
    ∃ rs, replay U v xs = some rs ∧ List.Forall₂ (Bill U v) xs rs ∧
      rs.length ≤ queryPolynomial.eval L ∧
      (xs.map (fun z => (input U v z).length)).sum + (rs.map Prod.snd).sum ≤
        p.eval L := by
  obtain ⟨p,hp⟩ := bill
  refine ⟨queryPolynomial * p.comp peakPoly,?_⟩
  intro r d U v hi hc xs L
  have hn : xs.length ≤ queryPolynomial.eval L := point_count_uniform U v hc
  obtain ⟨rs,he,hf,ht⟩ := hp U v xs
  refine ⟨certified U v hi hc,rs,he,hf,hf.length_eq.symm.le.trans hn,ht.trans ?_⟩
  rw [eval_mul,eval_comp]
  exact Nat.mul_le_mul hn (evalMono _ (peak_uniform U v hc))

end FlatnessBits.Rounded
