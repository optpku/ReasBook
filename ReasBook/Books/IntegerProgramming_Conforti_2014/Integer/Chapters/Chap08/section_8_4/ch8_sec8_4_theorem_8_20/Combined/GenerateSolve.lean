/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Cost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Transfer.Costs

/-! Use the very same bank to obtain one representative per nonempty
label and to perform budget search. Neither list nor answers are inputs. -/

namespace CuttingStockProblem.Cells820.Combined
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

def run : Option (p.Table × Windows.Bill × Stats) := do
  let (L,b) ← Windows.generate p (bank (Windows.slot m))
  let (t,s) ← Transfer.solve p bank L
  return (t,b,s)

noncomputable def bound : Polynomial ℕ :=
  Windows.billPoly m (bank (Windows.slot m)) + countPoly m * capPoly bank

/-- Counts all instructions of both families of integer feasibility
calls and the bits sent and received during label generation. -/
def charged (b : Windows.Bill) (s : Stats) :=
  b.sent + b.received + b.instructions + s.instructions

theorem run_spec (h : Certified bank) :
    ∃ t b s, run p bank = some (t,b,s) ∧
      b.calls = (Windows.active p).length^(m+1) ∧
      b.calls + s.calls ≤ Windows.limit m p.fieldBits + countBound m p.fieldBits ∧
      b.calls + s.calls ≤ b.instructions + s.instructions ∧
      charged b s ≤ (bound bank).eval p.fieldBits ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨L,b,hg,hcover,hlen,_,_,hh⟩ :=
    Windows.generate_spec p _ (h (Windows.slot m))
  obtain ⟨hb,_,hr,hcost⟩ := Windows.measured_le p _ b hh
  obtain ⟨t,s,hs,hcalls,hlo,hhi,ht⟩ := Transfer.solve_bound p bank L hcover h
  have hsc : s.calls ≤ countBound m p.fieldBits :=
    hcalls.trans (Transfer.calls_mono _ _ hlen)
  refine ⟨t,b,s,by simp [run,hg,hs],hh.1,Nat.add_le_add hb hsc,
    Nat.add_le_add ((Nat.le_add_left _ _).trans hr) hlo,?_,ht⟩
  rw [bound,eval_add,eval_mul,poly_count]
  exact Nat.add_le_add hcost (hhi.trans (Nat.mul_le_mul_right _ hsc))

/-- The program bank and the polynomial are chosen before the widths
and demands. The bound excludes local work outside these charges. -/
theorem fixed_calls (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ t b s, run q e = some (t,b,s) ∧
        b.calls + s.calls ≤ b.instructions + s.instructions ∧
        charged b s ≤ P.eval q.fieldBits ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,h⟩ := bank_exists m
  refine ⟨e,bound e,h,fun q => ?_⟩
  obtain ⟨t,b,s,hs,_,_,hr⟩ := run_spec q e h
  exact ⟨t,b,s,hs,hr⟩

end CuttingStockProblem.Cells820.Combined
