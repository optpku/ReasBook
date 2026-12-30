/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Port

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

/-- Consume a prepared row by sharing its endpoint list. In particular
the sender need not evaluate the label, or look up a row by label. -/
def tagged {α : Type} (input : Bits) (r : α × Ranges) : Bits × ℕ :=
  port input r.2

variable {m : ℕ} (p : CuttingStockProblem m)

theorem tagged_spec {as : List (Window p)} {r : Window p × Ranges}
    (hr : r ∈ as.map (fun a => (a,endpoints p a))) :
    (tagged (BitRun.input p) r).1 = Windows.payload p r.1 ∧
    (tagged (BitRun.input p) r).2 = charge p r.1 ∧
    (tagged (BitRun.input p) r).2 ≤ (visitPoly m).eval p.fieldBits := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨port_eq p a,rfl,port_poly p a⟩

theorem tagged_sum (as : List (Window p)) :
    ((as.map (fun a => (a,endpoints p a))).map
      (fun r => (tagged (BitRun.input p) r).2)).sum = accumulated p as := by
  rw [List.map_map]
  rfl

/-- The equality and cost contract use the very same supplied rows. -/
theorem prepared (rs : List (Window p × Ranges))
    (hr : rs = (windows p).map (fun a => (a,endpoints p a))) :
    (∀ r ∈ rs, (tagged (BitRun.input p) r).1 = Windows.payload p r.1 ∧
      (tagged (BitRun.input p) r).2 ≤ single m p.fieldBits) ∧
    (rs.map (fun r => (tagged (BitRun.input p) r).2)).sum = allSteps p ∧
    (rs.map (fun r => (tagged (BitRun.input p) r).2)).sum ≤ (generationPoly m).eval p.fieldBits := by
  subst rs
  rw [tagged_sum]
  refine ⟨?_,rfl,allSteps_le p⟩
  intro r h
  obtain ⟨h₁,h₂,_⟩ := tagged_spec p h
  exact ⟨h₁,h₂.le.trans (charge_le p r.1)⟩

end CuttingStockProblem.Cells820.BoxPacket
