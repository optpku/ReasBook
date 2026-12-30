/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Route

namespace CuttingStockProblem.Cells820.SearchDecode
open Combined Polynomial BitRun
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Obtain the output field width from the original problem stream. -/
def finish (problem : Word) (rows : BitRun.Rows) : Work Word := do
  let w ← parseWord problem
  Writeback.writeRows w.1 rows

theorem finish_eq (t : p.Table) :
    (finish (input p) (render p t)).out = (Writeback.writeTable p t).out ∧
    (finish (input p) (render p t)).steps =
      (Writeback.writeTable p t).steps + (2*p.fieldBits+2) := by
  simp only [finish,input,parseWord_spec,bind_out,bind_steps,render,
    Writeback.writeRows_repr p Nat.bits Writeback.value_bits,Writeback.writeTable_eq]
  rw [show (stock p).length = p.fieldBits from Binary.word_length ..]
  exact ⟨trivial,by omega⟩

/-- Search operates on bit-list replies, including the final table. -/
def run : Option (Word × Windows.Bill × Control.Bill × ℕ × ℕ × ℕ × ℕ) := do
  let (L,b) ← Windows.generate p (bank (Windows.slot m))
  let l := Assembly.build (List.ofFn p.demand) L
  let (some rs,s,k,r) ← enact p bank l.out | none
  let w := finish (input p) rs
  return (w.out,b,s,l.steps,k,w.steps,r)

def expense (b : Windows.Bill) (s : Control.Bill) (g k w r : ℕ) :=
  Assembly.expense b s g k w + r

noncomputable def estimate : Polynomial ℕ :=
  Assembly.estimate bank + (C 2*X + C 2) + countPoly m * costPoly m

theorem run_spec (ok : Certified bank) :
    ∃ bits b s g k w r t, run p bank = some (bits,b,s,g,k,w+(2*p.fieldBits+2),r) ∧
      Assembly.run p bank = some (bits,b,s,g,k,w) ∧
      r ≤ s.solver.calls * unitCost m (digits p) ∧
      r ≤ (countPoly m * costPoly m).eval p.fieldBits ∧
      expense b s g k (w+(2*p.fieldBits+2)) r ≤ (estimate bank).eval p.fieldBits ∧
      Fast820.unpack p bits = some t ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨t,b,s,_,hr,L,h⟩ := schedule_spec p bank ok
  obtain ⟨k,hk,_⟩ := Packed.enact_spec p (Control.deck bank) (Transfer.jobs p L)
    (fun _ hj => Transfer.fits p L hj) h.scheduled
  obtain ⟨r,hz,hu⟩ := search_spec p bank ok L hk
  have hw := Writeback.writeTable_spec p h.optimal (run_length p bank hr)
  have ha : Assembly.run p bank = some ((Writeback.writeTable p t).out,b,s,
      (Assembly.build (List.ofFn p.demand) L).steps,k,(Writeback.writeTable p t).steps) := by
    simp [Assembly.run,h.generated,Assembly.build_eq,hk]
  obtain ⟨_,_,_,_,_,_,_,hs,_,_,_,he,_⟩ := Assembly.run_spec p bank ok
  rw [ha] at hs
  cases hs
  have hc : r ≤ (countPoly m * costPoly m).eval p.fieldBits := by
    rw [eval_mul,poly_count,eval_cost]
    exact hu.trans (Nat.mul_le_mul_right _ h.calls)
  refine ⟨_,_,_,_,_,_,r,t,?_,ha,hu,hc,?_,hw.unpack,h.exactSupply,h.optimal⟩
  · simp [run,h.generated,Assembly.build_eq,hz,(finish_eq p t).1,(finish_eq p t).2]
  · rw [estimate,eval_add,eval_add,eval_add,eval_mul,eval_C,eval_X]
    unfold expense
    unfold Assembly.expense Packed.accounted at he ⊢
    omega

/-- Fixed dimension only. No product or uniform degree bound is implied. -/
theorem fixed (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ bits b s g k w r t, run q e = some (bits,b,s,g,k,w,r) ∧
        r ≤ (countPoly m * costPoly m).eval q.fieldBits ∧
        expense b s g k w r ≤ P.eval q.fieldBits ∧
        Fast820.unpack q bits = some t ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,he⟩ := bank_exists m
  refine ⟨e,estimate e,he,fun q => ?_⟩
  obtain ⟨bits,b,s,g,k,w,r,t,hr,_,_,hc⟩ := run_spec q e he
  exact ⟨bits,b,s,g,k,_,r,t,hr,hc⟩

end CuttingStockProblem.Cells820.SearchDecode
