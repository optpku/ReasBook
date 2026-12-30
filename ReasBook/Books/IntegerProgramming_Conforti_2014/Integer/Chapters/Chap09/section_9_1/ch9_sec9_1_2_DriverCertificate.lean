/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverWinner

namespace FlatnessBits.Driver
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open BallSpace BallGain BallBox Central
open UpdateSize (numbering)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose RowArithmetic.mul RowArithmetic.sub
  RowDigit.add FieldOffset.cell FieldOffset.offset AxisVisit.each BallObjective.oracle
  UpdateCode.writeState

variable {m n : ℕ}

open FlatnessSupport Columns AxisCost Polynomial
attribute [local irreducible] winner

/-- The machine stops with the direct triangular matrix. Its inverse has
the required encoding and a separate size bound. No inversion time is charged here. -/
theorem direct_certificate : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ (D : Shape d) (x : Fin d → ℚ) (t : ℕ),
      Lower D ∧ IsUnit D.det ∧ Trace winner (system U v) (system D x) t ∧
      FrameRounding.Valid U v (system D⁻¹ x) ∧
      (system U v).length + t + (system D⁻¹ x).length ≤
        p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨f,hf⟩ := winner_cost
  obtain ⟨g,hg⟩ := Rounded.output_uniform
  refine ⟨f + g,?_⟩
  intro r d U v hi hc
  obtain ⟨_,hu,t,ht,hb⟩ := hf U v hi hc
  let z := Rounded.chosen U v
  have he : system (mat z)⁻¹ (vec z) = Rounded.compute U v := by
    change _ = system (solve (mat z) d) (vec z)
    rw [inverse _ (triangular z) hu]
  refine ⟨mat z,vec z,t,triangular z,hu,ht,?_,?_⟩
  · rw [he]
    exact Rounded.certified U v hi hc
  · rw [he, eval_add]
    exact Nat.add_le_add hb (hg U v hi hc)

end FlatnessBits.Driver
