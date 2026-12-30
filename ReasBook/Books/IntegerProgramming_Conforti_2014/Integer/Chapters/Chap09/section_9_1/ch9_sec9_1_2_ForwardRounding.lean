/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardLoop

namespace FlatnessBits.Forward
open scoped Matrix
open FlatnessSupport BallGain Columns
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose AxisVisit.each AxisProduct.entry
  FieldOffset.cell FieldOffset.offset AxisInverse.sameIndex GaugeProduct.difference
  UpdateCode.totalDiv
variable {n : ℕ}

open BallSpace Central AxisCost Polynomial
attribute [local irreducible] Driver.winner invert
def program := Driver.winner.seq invert

variable {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem program_ok (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    program.Emits (system A b) (Rounded.compute A b) := by
  let z := Rounded.chosen A b
  have hu := Rounded.regular A b hi hc
  have he : Rounded.compute A b = system (mat z)⁻¹ (vec z) := by
    change system (solve (mat z) n) (vec z) = _
    rw [inverse _ (triangular z) hu]
  rw [he]
  exact chain (Driver.winner_ok A b hc) (invert_ok (mat z) (vec z) (triangular z) hu)

attribute [local irreducible] program

theorem measured : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ t, Trace program (system U v) (Rounded.compute U v) t ∧
      FrameRounding.Valid U v (Rounded.compute U v) ∧
      (system U v).length + t + (Rounded.compute U v).length ≤
        p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨a,ha⟩ := program.polynomial
  obtain ⟨g,hg⟩ := Rounded.output_uniform
  refine ⟨(X + a).comp (7 * X + 2) + g,?_⟩
  intro r d U v hi hc
  obtain ⟨t,ht,hb⟩ := exact_steps (program_ok U v hi hc)
  refine ⟨t,ht,Rounded.certified U v hi hc,?_⟩
  rw [eval_add]
  refine Nat.add_le_add ?_ (hg U v hi hc)
  have hn := DirectionCharge.dimension U v hc
  have hs : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have hl : (system U v).length ≤ 7 * rational_linear_system_encoding_size U v + 2 := by
    have := (size_bounds U v).2
    omega
  have he (l : ℕ) : (7 * X + 2 : Polynomial ℕ).eval l = 7 * l + 2 := by simp
  rw [eval_comp, he]
  apply le_trans _ (evalMono (X + a) hl)
  rw [eval_add, eval_X, ha]
  exact Nat.add_le_add le_rfl hb

theorem uniform : ∃ s : Solver, ∀ d, RoundingCorrect s d := by
  obtain ⟨p,hp⟩ := program.polynomial
  refine ⟨⟨program.code,p⟩,?_⟩
  intro d r U v hi hc
  obtain ⟨C,a,hu,hin,hout,he,_⟩ := Rounded.certified U v hi hc
  refine ⟨C,a,hu,hin,hout,?_⟩
  rw [← he]
  exact BitRoutine.to_solver p hp (program_ok U v hi hc)

theorem compose : UniformEllipsoidFlatness → UniformPolytopeFlatness := by
  rintro ⟨q,hq⟩
  obtain ⟨p,hp⟩ := uniform
  exact ⟨⟨p,q⟩, fun d => polytope_of_rounding_and_ellipsoid (hp d) (hq d)⟩

end FlatnessBits.Forward
