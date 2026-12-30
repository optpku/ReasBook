/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateCells

namespace FlatnessBits.UpdateCode
open scoped Matrix
open Binary BitRoutine FieldOps FieldOffset AxisFold
open GraphJoin (concat together)
open AxisProduct (packet rowCount rowDim skip rows columns)
open VertexQuotient (literal constantQ divide divided)
open GaugeProduct (product times minus difference)
open TrialTransport (plus added)
open Central (State rate ceilingRoot)
open QueueCount (marks)
attribute [local irreducible] AxisFold.dot AxisFold.total GaugeProduct.product GaugeProduct.difference
  VertexQuotient.divide TrialTransport.plus SharpChoice.choose

open AxisVisit (each each_spec)
attribute [local irreducible] entry centerCode

variable {ι : Type} [Fintype ι] {k : ℕ}
variable (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ)
local notation "T" => data e S d
local notation "U" => (d ᵥ* Prod.fst S)

variable [DecidableEq ι]

def line := each rowDim entry
def rowsCode := each rowCount line
def vectorCode := each rowCount centerCode
def countCode := rowCount.seq InputAxis.binary
def program := together (together (together countCode countCode) rowsCode) vectorCode
def output := system (mat e (Central.advance S d)) ((Central.advance S d).2 ∘ e)

theorem line_ok (i : Fin k) :
    line.Emits (natural i.val ++ T) (rationals ((mat e (Central.advance S d)) i)) := by
  rw [rationals, List.ofFn_eq_map, List.flatMap_map]
  exact each_spec (inner e S d i) _ (entry_ok e S d i)

theorem program_ok : program.Emits T (output e S d) := by
  have hv : vectorCode.Emits T (rationals ((Central.advance S d).2 ∘ e)) := by
    rw [rationals, List.ofFn_eq_map, List.flatMap_map]
    exact each_spec (number e S d) _ (center_ok e S d)
  unfold output
  conv => rhs; rw [system, List.ofFn_eq_map, List.flatMap_map]
  have hh := chain (number e S d) (InputAxis.encoded k)
  exact concat (concat (concat hh hh) (each_spec (number e S d) _ (line_ok e S d))) hv

end FlatnessBits.UpdateCode
