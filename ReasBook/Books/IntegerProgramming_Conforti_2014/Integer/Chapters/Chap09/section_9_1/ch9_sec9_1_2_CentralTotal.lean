/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralReplay

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Polynomial AxisCost
attribute [local irreducible] BallObjective.oracle

theorem replay_total : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    let xs := queries U v (inputBits U v)
    let L := rational_linear_system_encoding_size U v
    FrameRounding.Valid U v (rounding U v) ∧
    ∃ rs, replay U v xs = some rs ∧ List.Forall₂ (Bill U v) xs rs ∧
      rs.length ≤ queryPolynomial.eval L ∧
      (xs.map (fun z => (input U v z).length)).sum + (rs.map Prod.snd).sum ≤
        p.eval (L + peak U v xs) := by
  obtain ⟨p,hp⟩ := bill
  refine ⟨queryPolynomial * p,?_⟩
  intro r d U v hi hc xs L
  have hn : xs.length ≤ queryPolynomial.eval L := uniform_queries U v hc
  obtain ⟨rs,he,hf,ht⟩ := hp U v xs
  refine ⟨correct U v hi hc,rs,he,hf,hf.length_eq.symm.le.trans hn,ht.trans ?_⟩
  rw [eval_mul]
  exact Nat.mul_le_mul (hn.trans (evalMono _ (Nat.le_add_right _ _)))
    (evalMono _ (Nat.le_add_left _ _))

end FlatnessBits.Central
