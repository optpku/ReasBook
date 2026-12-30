/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverSeed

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

open FlatnessSupport
open UpdateSize (depth digits)
attribute [local irreducible] systemSize dimensionCode times plus lit

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

local notation "X₀" => system A b
local notation "L₀" => rational_linear_system_encoding_size A b

open AxisCost Polynomial
attribute [local irreducible] initialCode placesCode clockCode loop
def initView := together (copyBits.seq (wrap false)) initialCode
def initFocus := together (placesCode.seq (wrap false)) initView
def prepare := together (clockCode.seq (wrap false)) (initFocus.seq (wrap false))
def program := prepare.seq loop

theorem init_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    prepare.Emits X₀ (start A b) := by
  have hv : initView.Emits X₀ (view A b (seed A b)) :=
    concat (chain (copy_spec _) (framed _)) (initial_ok A b hc)
  have hf : initFocus.Emits X₀ (focus (digits A b) (view A b (seed A b))) :=
    concat (chain (places_ok A b hc) (framed _)) hv
  rw [start, tape, List.append_nil]
  exact concat (chain (clock_ok A b hc) (framed _)) (chain hf (framed _))

theorem program_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    program.Emits X₀ (output A b) :=
  chain (init_ok A b hc) (loop_start A b hc)

attribute [local irreducible] program

theorem measured : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ t, Trace program (system U v) (output U v) t ∧
      (system U v).length + t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨a,ha⟩ := program.polynomial
  refine ⟨(X + a).comp (7 * X + 2),?_⟩
  intro r d U v hc
  obtain ⟨t,ht,hb⟩ := exact_steps (program_ok U v hc)
  refine ⟨t,ht,?_⟩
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

end FlatnessBits.Driver
