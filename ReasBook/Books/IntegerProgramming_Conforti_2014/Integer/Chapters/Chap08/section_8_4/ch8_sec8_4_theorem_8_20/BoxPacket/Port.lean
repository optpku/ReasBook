/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Power

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

/-- Pair-valued interface for a controller. The table is an input:
the executable does not evaluate tags, endpoints or the reference payload. -/
def port (input : Bits) (es : Ranges) : Bits × ℕ :=
  let w := transmit input es
  (w.out,w.steps)

variable {m : ℕ} (p : CuttingStockProblem m) (a : Window p)

theorem port_eq :
    (port (BitRun.input p) (endpoints p a)).1 = Windows.payload p a :=
  transmit_eq p a

theorem port_bound :
    (port (BitRun.input p) (endpoints p a)).2 ≤ single m p.fieldBits :=
  charge_le p a

theorem port_poly :
    (port (BitRun.input p) (endpoints p a)).2 ≤ (visitPoly m).eval p.fieldBits := by
  rw [eval_visit]
  exact port_bound p a

/-- Bridge from a table producer indexed by coordinates to the exact
controller port. The premise specifies the encoding, not activity. -/
lemma port_ofFn (xs : Fin (m+1) → Word × Word)
    (h : ∀ i, xs i = interval p a (finSuccEquiv m i)) :
    port (BitRun.input p) (List.ofFn xs) = (Windows.payload p a,charge p a) := by
  have he : List.ofFn xs = endpoints p a := congrArg List.ofFn (funext h)
  rw [he]
  exact Prod.ext (port_eq p a) rfl

theorem port_sum (as : List (Window p)) :
    ((as.map (endpoints p)).map (fun es => (port (BitRun.input p) es).2)).sum =
      accumulated p as := by
  rw [List.map_map]
  rfl

theorem port_all :
    (((windows p).map (endpoints p)).map (fun es => (port (BitRun.input p) es).2)).sum ≤
      (generationPoly m).eval p.fieldBits := by
  rw [port_sum]
  exact allSteps_le p

end CuttingStockProblem.Cells820.BoxPacket
