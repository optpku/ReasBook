/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.Route

namespace CuttingStockProblem.Cells820.Combined.Packed
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Search packets are assembled inside probe. The last two fields
count the steps of packet preparation/delivery and final writing. -/
def deliver : Option (List Bool × Windows.Bill × Control.Bill × ℕ × ℕ) := do
  let (L,b) ← Windows.generate p (bank (Windows.slot m))
  let (some t,s,k) ← enact p (Control.deck bank) (Transfer.jobs p L) | none
  let w := Writeback.writeTable p t
  return (w.out,b,s,k,w.steps)

/-- Only phases with verified meters are included. In particular the
generation of the list of jobs and parsing of solver replies are excluded. -/
def accounted (b : Windows.Bill) (s : Control.Bill) (k w : ℕ) :=
  scheduledCost b s + k + w

theorem deliver_spec (ok : Certified bank) :
    ∃ bits b s k w L t, deliver p bank = some (bits,b,s,k,w) ∧
      stream p bank = some (bits,b,s,w) ∧ Receipt p bank L t b s ∧
      k ≤ s.solver.calls * Fast820.limit p 2048000 7 ∧ Writeback.Written p t bits w := by
  obtain ⟨t,b,s,hs,hr,L,h⟩ := schedule_spec p bank ok
  obtain ⟨k,hk,hb⟩ := enact_spec p (Control.deck bank) (Transfer.jobs p L)
    (fun _ hj => Transfer.fits p L hj) h.scheduled
  have hw := Writeback.writeTable_spec p h.optimal (run_length p bank hr)
  exact ⟨_,b,s,k,_,L,t,by simp [deliver,h.generated,hk],by simp [stream,hs],h,hb,hw⟩

noncomputable def unitBound (m a c : ℕ) : Polynomial ℕ :=
  (X + C 1) * C (a * 2^(c*m))

lemma unit_bound (a c : ℕ) :
    Fast820.limit p a c ≤ (unitBound m a c).eval p.fieldBits := by
  rw [unitBound,eval_mul,eval_add,eval_C,eval_X,eval_C]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (log_le p.field_fits))

noncomputable def accountedBound : Polynomial ℕ :=
  scheduledBound bank + countPoly m * unitBound m 2048000 7 + unitBound m 19 3

theorem fixed_dimension (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ bits b s k w t, deliver q e = some (bits,b,s,k,w) ∧
        Fast820.unpack q bits = some t ∧ bits.length ≤ Fast820.limit q 3 3 ∧
        k ≤ s.solver.calls * Fast820.limit q 2048000 7 ∧
        accounted b s k w ≤ P.eval q.fieldBits ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,h⟩ := bank_exists m
  refine ⟨e,accountedBound e,h,fun q => ?_⟩
  obtain ⟨bits,b,s,k,w,_,t,hd,_,r,hk,hw⟩ := deliver_spec q e h
  refine ⟨bits,b,s,k,w,t,hd,hw.unpack,hw.size_le,hk,?_,r.exactSupply,r.optimal⟩
  rw [accountedBound,eval_add,eval_add,eval_mul,poly_count]
  exact Nat.add_le_add (Nat.add_le_add r.cost (hk.trans (Nat.mul_le_mul r.calls
    (unit_bound q _ _)))) (hw.step_le.trans (unit_bound q _ _))

theorem accounted_not_product :
    ¬ ∃ C c : ℕ, ∀ q : CuttingStockProblem 1, ∃ e : Bank 1, ∃ bits b s k w,
      Certified e ∧ deliver q e = some (bits,b,s,k,w) ∧
      accounted b s k w ≤ Fast820.limit q C c := by
  rintro ⟨C,c,h⟩
  apply schedule_not_product
  refine ⟨C,c,fun q => ?_⟩
  obtain ⟨e,bits,b,s,k,w,ok,hd,hb⟩ := h q
  obtain ⟨u,a,d,i,j,_,_,hr,hu,_⟩ := deliver_spec q e ok
  rw [hd] at hr
  simp only [Option.some.injEq,Prod.mk.injEq] at hr
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hr
  exact ⟨e,_,_,_,_,ok,hu,le_trans (by unfold accounted; omega) hb⟩

end CuttingStockProblem.Cells820.Combined.Packed
