/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateTotal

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
def source (s : Bits) (w : ℕ) := frame s ++ List.replicate w true
local notation "W" => source T p

def clip (a b : BitRoutine) := (together (a.seq (wrap false)) b).seq Rounded.machine

theorem clip_ok {a b : BitRoutine} {s : Bits} {q : ℚ} {w : ℕ}
    (ha : a.Emits s (rational q)) (hb : b.Emits s (List.replicate w true)) :
    (clip a b).Emits s (rational (Rounded.down w q)) :=
  chain (concat (chain ha (framed _)) hb) (Rounded.machine_ok w q)

def roundedCell := clip (peek.tail.tail.seq entry) (both FieldOps.drop)
def roundedCoord := clip (peek.tail.seq centerCode) (FieldOps.drop.seq FieldOps.drop)

theorem roundedCell_ok (i j : Fin k) :
    roundedCell.Emits (query j.val i.val W)
      (rational ((Rounded.trim p (Central.advance S d)).1 (e i) (e j))) :=
  clip_ok (chain (carry _ (carry _ (peeked _ _))) (entry_ok e S d i j))
    (chain (skip _ _) (chain (skip _ _) (dropped _ _)))

theorem roundedCoord_ok (i : Fin k) :
    roundedCoord.Emits (natural i.val ++ W)
      (rational ((Rounded.trim p (Central.advance S d)).2 (e i))) :=
  clip_ok (chain (carry _ (peeked _ _)) (center_ok e S d i))
    (chain (skip _ _) (dropped _ _))

end FlatnessBits.UpdateCode
