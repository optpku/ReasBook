/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.GenerateSolve
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Writer

namespace CuttingStockProblem.Cells820.Combined
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

theorem result_bound (L : p.Plan) {t : p.Table} {s : Stats} {k lo hi : ℕ}
    (h : Transfer.bisect p bank (Transfer.jobs p L) k lo hi = some (t,s)) :
    t.length ≤ Writeback.bound m := by
  induction k generalizing lo hi s with
  | zero =>
    cases e : tryJobs p bank hi (Transfer.jobs p L) with
    | none => simp [Transfer.bisect,e] at h
    | some a =>
      obtain ⟨ans,r⟩ := a
      cases ans with
      | none => simp [Transfer.bisect,e] at h
      | some u =>
        simp [Transfer.bisect,e] at h
        obtain ⟨j,hj,hu⟩ := Writeback.tryJobs_length p bank e
        obtain ⟨ha,_,hb⟩ := (Transfer.mem_jobs p L _ _).mp hj
        rw [← h.1,hu,Writeback.bound]
        exact (Nat.add_le_add ha hb).trans_eq (by ring)
  | succ k ih =>
    cases e : tryJobs p bank ((lo+hi)/2) (Transfer.jobs p L) with
    | none => simp [Transfer.bisect,e] at h
    | some a =>
      obtain ⟨ans,r⟩ := a
      cases ans with
      | none =>
        cases hb : Transfer.bisect p bank (Transfer.jobs p L) k ((lo+hi)/2+1) hi with
        | none => simp [Transfer.bisect,e,hb] at h
        | some z =>
          obtain ⟨u,v⟩ := z
          simp [Transfer.bisect,e,hb] at h
          rw [h.1] at hb
          exact ih hb
      | some _ =>
        cases hb : Transfer.bisect p bank (Transfer.jobs p L) k lo ((lo+hi)/2) with
        | none => simp [Transfer.bisect,e,hb] at h
        | some z =>
          obtain ⟨u,v⟩ := z
          simp [Transfer.bisect,e,hb] at h
          rw [h.1] at hb
          exact ih hb

theorem run_length {t : p.Table} {b : Windows.Bill} {s : Stats}
    (h : run p bank = some (t,b,s)) : t.length ≤ Writeback.bound m := by
  cases hg : Windows.generate p (bank (Windows.slot m)) with
  | none => simp [run,hg] at h
  | some pair =>
    obtain ⟨L,c⟩ := pair
    cases hs : Transfer.solve p bank L with
    | none => simp [run,hg,hs] at h
    | some r =>
      obtain ⟨u,d⟩ := r
      simp [run,hg,hs] at h
      rw [← h.1]
      exact result_bound p bank L hs

/-- The counters returned with the stream are for kernel calls, generator
traffic and the final writer. They do not include all intermediate work. -/
def serialize : Option (List Bool × Windows.Bill × Stats × ℕ) := do
  let (t,b,s) ← run p bank
  let w := Writeback.writeTable p t
  return (w.out,b,s,w.steps)

theorem serialize_spec (ok : Certified bank) :
    ∃ bits b s k t, serialize p bank = some (bits,b,s,k) ∧
      Writeback.Written p t bits k ∧
      b.calls + s.calls ≤ b.instructions + s.instructions ∧
      charged b s ≤ (bound bank).eval p.fieldBits ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨t,b,s,hs,_,_,hc,hb,ht,ho⟩ := run_spec p bank ok
  have hw := Writeback.writeTable_spec p ho (run_length p bank hs)
  exact ⟨_,b,s,_,t,by simp [serialize,hs],hw,hc,hb,ht,ho⟩

/-- One bank works for all inputs of this dimension. The sum covers
the two families of ILP calls, generator traffic and final writing only. -/
theorem fixed_stream (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ bits b s k t, serialize q e = some (bits,b,s,k) ∧
        Fast820.unpack q bits = some t ∧ bits.length ≤ Fast820.limit q 3 3 ∧
        k ≤ Fast820.limit q 19 3 ∧
        b.calls + s.calls ≤ b.instructions + s.instructions ∧
        charged b s + k ≤ P.eval q.fieldBits + Fast820.limit q 19 3 ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,h⟩ := bank_exists m
  refine ⟨e,bound e,h,fun q => ?_⟩
  obtain ⟨bits,b,s,k,t,hs,hw,hc,hb,ht⟩ := serialize_spec q e h
  exact ⟨bits,b,s,k,t,hs,hw.unpack,hw.size_le,hw.step_le,hc,Nat.add_le_add hb hw.step_le,ht⟩

end CuttingStockProblem.Cells820.Combined
