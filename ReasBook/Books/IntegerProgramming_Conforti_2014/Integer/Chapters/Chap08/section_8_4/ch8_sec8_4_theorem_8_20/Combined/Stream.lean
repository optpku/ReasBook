/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.Reply
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.WindowsCount

namespace CuttingStockProblem.Cells820.Combined
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Use the controller instead of plain bisection. No check, proof or
candidate list is supplied at runtime apart from the static bank. -/
def stream : Option (List Bool × Windows.Bill × Control.Bill × ℕ) := do
  let (t,b,s) ← schedule p bank
  let w := Writeback.writeTable p t
  return (w.out,b,s,w.steps)

theorem stream_spec (ok : Certified bank) :
    ∃ bits b s k L t, stream p bank = some (bits,b,s,k) ∧
      serialize p bank = some (bits,b,s.solver,k) ∧
      Receipt p bank L t b s ∧ Writeback.Written p t bits k ∧
      ∃ q ∈ Transfer.jobs p L, ∃ out B r, B ≤ goal p ∧
        FlatnessBits.run (selectKernel p bank q).code (payload p q B)
          ((selectKernel p bank q).fuel (payload p q B).length) = some (out,r) ∧
        (Writeback.receive p q out).out = bits ∧
        (Writeback.receive p q out).steps ≤ Fast820.limit p 39 3 := by
  obtain ⟨t,b,s,hs,hu,L,h⟩ := schedule_spec p bank ok
  have hw := Writeback.writeTable_spec p h.optimal (run_length p bank hu)
  obtain ⟨B,q,k,out,hB,hq,_,hr,he,_,_,ht⟩ := reply p bank ok h
  exact ⟨_,b,s,_,L,t,by simp [stream,hs],by simp [serialize,hu],h,hw,q,hq,out,B,k,hB,hr,he,ht⟩

/-- The polynomial covers generation traffic, all ILP instructions
and the controller. Add the final writer once. The wire decoder in
stream_spec is an alternative output route, not a second writing fee. -/
theorem fixed_schedule (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ bits b s k t, stream q e = some (bits,b,s,k) ∧
        Fast820.unpack q bits = some t ∧ bits.length ≤ Fast820.limit q 3 3 ∧
        scheduledCost b s + k ≤ P.eval q.fieldBits + Fast820.limit q 19 3 ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,h⟩ := bank_exists m
  refine ⟨e,scheduledBound e,h,fun q => ?_⟩
  obtain ⟨bits,b,s,k,_,t,hs,_,r,hw,_⟩ := stream_spec q e h
  exact ⟨bits,b,s,k,t,hs,hw.unpack,hw.size_le,Nat.add_le_add r.cost hw.step_le,
    r.exactSupply,r.optimal⟩

theorem schedule_not_product :
    ¬ ∃ C c : ℕ, ∀ q : CuttingStockProblem 1, ∃ e : Bank 1, ∃ bits b s k,
      Certified e ∧ stream q e = some (bits,b,s,k) ∧
      scheduledCost b s + k ≤ Fast820.limit q C c := by
  rintro ⟨C,c,h⟩
  apply generator_not_product
  refine ⟨C,c,fun q => ?_⟩
  obtain ⟨e,bits,b,s,k,ok,hs,hb⟩ := h q
  obtain ⟨u,a,d,j,_,_,hr,hu,_⟩ := stream_spec q e ok
  rw [hs] at hr
  simp only [Option.some.injEq,Prod.mk.injEq] at hr
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hr
  exact ⟨e,_,_,_,_,ok,hu,le_trans (by unfold scheduledCost; omega) hb⟩

end CuttingStockProblem.Cells820.Combined
