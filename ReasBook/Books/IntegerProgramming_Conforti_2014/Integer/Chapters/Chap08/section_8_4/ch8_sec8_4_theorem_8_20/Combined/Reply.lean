/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.Schedule
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Trace

namespace CuttingStockProblem.Cells820.Combined
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- The budget and the table come from the terminal call, even when
previous positive probes discarded their tables. -/
theorem last_call (l : List (Job p)) {t : p.Table} {s : Stats} {k lo hi : ℕ}
    (h : Transfer.bisect p bank l k lo hi = some (t,s)) (span : lo ≤ hi + 1) :
    ∃ B, B ≤ hi ∧ ∃ q ∈ l, ∃ r,
      call p q B (selectKernel p bank q) = some (some t,r) := by
  induction k generalizing lo hi s with
  | zero =>
    cases e : tryJobs p bank hi l with
    | none => simp [Transfer.bisect,e] at h
    | some a =>
      obtain ⟨(_|u),r⟩ := a
      · simp [Transfer.bisect,e] at h
      simp [Transfer.bisect,e] at h
      rw [h.1] at e
      exact ⟨hi,le_rfl,Writeback.try_last p bank e⟩
  | succ k ih =>
    cases e : tryJobs p bank ((lo+hi)/2) l with
    | none => simp [Transfer.bisect,e] at h
    | some a =>
      obtain ⟨(_|u),r⟩ := a
      · cases hb : Transfer.bisect p bank l k ((lo+hi)/2+1) hi with
        | none => simp [Transfer.bisect,e,hb] at h
        | some z =>
          obtain ⟨y,v⟩ := z
          simp [Transfer.bisect,e,hb] at h
          rw [h.1] at hb
          exact ih hb (by omega)
      · cases hb : Transfer.bisect p bank l k lo ((lo+hi)/2) with
        | none => simp [Transfer.bisect,e,hb] at h
        | some z =>
          obtain ⟨y,v⟩ := z
          simp [Transfer.bisect,e,hb] at h
          rw [h.1] at hb
          obtain ⟨B,hB,hq⟩ := ih hb (by omega)
          exact ⟨B,by omega,hq⟩

theorem reply (ok : Certified bank) {L : p.Plan} {t : p.Table} {b : Windows.Bill}
    {s : Control.Bill} (r : Receipt p bank L t b s) :
    ∃ B q k out, B ≤ goal p ∧ q ∈ Transfer.jobs p L ∧
      call p q B (selectKernel p bank q) = some (some t,k) ∧
      FlatnessBits.run (selectKernel p bank q).code (payload p q B)
        ((selectKernel p bank q).fuel (payload p q B).length) = some (out,k) ∧
      (Writeback.receive p q out).out = (Writeback.writeTable p t).out ∧
      Fast820.unpack p (Writeback.receive p q out).out = some t ∧
      (Writeback.receive p q out).out.length ≤ Fast820.limit p 3 3 ∧
      (Writeback.receive p q out).steps ≤ Fast820.limit p 39 3 := by
  obtain ⟨B,hB,q,hq,k,hk⟩ := last_call p bank (Transfer.jobs p L) r.found (Nat.zero_le _)
  have hc := Transfer.for_job p bank ok (Transfer.fits p L hq)
  have hj : q.1.length + q.2 ≤ Writeback.bound m := by
    obtain ⟨hl,_,hh⟩ := (Transfer.mem_jobs p L _ _).mp hq
    exact (Nat.add_le_add hl hh).trans_eq (by unfold Writeback.bound; ring)
  obtain ⟨a,z,h,ht,hr⟩ := Writeback.call_reply p hc hk
  have ho := r.optimal
  subst t
  refine ⟨B,q,k,_,hB,hq,hk,hr,?_,Writeback.receive_spec p q a z h.1 ho hj⟩
  exact (Writeback.receive_exact p q a z h.1 ho).1.trans (Writeback.writeTable_exact p _).1.symm

end CuttingStockProblem.Cells820.Combined
