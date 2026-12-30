/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateFuse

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
open DescentPacket (wrap framed)
attribute [local irreducible] entry centerCode Rounded.machine

variable {ι : Type} [Fintype ι] {k : ℕ}
variable (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ)
local notation "T" => data e S d
local notation "U" => (d ᵥ* Prod.fst S)

variable [DecidableEq ι] (p : ℕ)

local notation "W" => source T p

attribute [local irreducible] roundedCell roundedCoord

def writeState := together (together (together (peek.seq countCode) (peek.seq countCode))
  (each (peek.seq rowCount) (each (peek.tail.seq rowDim) roundedCell)))
  (each (peek.seq rowCount) roundedCoord)

def encode (s : State ι) := system (mat e s) (s.2 ∘ e)

theorem write_ok :
    writeState.Emits W (encode e (Rounded.trim p (Central.advance S d))) := by
  let Z := Rounded.trim p (Central.advance S d)
  have hn : (peek.seq rowCount).Emits W (marks k) := chain (peeked _ _) (number e S d)
  have hh : (peek.seq countCode).Emits W (natural k) :=
    chain (peeked _ _) (chain (number e S d) (InputAxis.encoded k))
  have hl (i : Fin k) : (each (peek.tail.seq rowDim) roundedCell).Emits
      (natural i.val ++ W) (rationals ((mat e Z) i)) := by
    rw [rationals, List.ofFn_eq_map, List.flatMap_map]
    exact each_spec (chain (carry _ (peeked _ _)) (inner e S d i)) _ (roundedCell_ok e S d p i)
  have hv : (each (peek.seq rowCount) roundedCoord).Emits W (rationals (Z.2 ∘ e)) := by
    rw [rationals, List.ofFn_eq_map, List.flatMap_map]
    exact each_spec hn _ (roundedCoord_ok e S d p)
  unfold encode
  conv => rhs; rw [system, List.ofFn_eq_map, List.flatMap_map]
  exact concat (concat (concat hh hh) (each_spec hn _ hl)) hv

theorem next_ok (b : ℕ) :
    writeState.Emits (source T (Rounded.places (Fintype.card ι) b))
      (encode e (Rounded.step b S d)) :=
  write_ok e S d _

end FlatnessBits.UpdateCode
