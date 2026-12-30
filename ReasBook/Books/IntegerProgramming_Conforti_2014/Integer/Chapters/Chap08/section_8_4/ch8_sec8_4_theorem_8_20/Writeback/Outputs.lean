/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Writer

namespace CuttingStockProblem.Cells820.Writeback
variable {m : ℕ} (p : CuttingStockProblem m)
variable {q : Job p} {B : ℕ} {t : p.Table}

/-- Intermediate witnesses need not be optimal. Their output volume is
still bounded. Losslessness is characterized separately. -/
structure OutputSize (t : p.Table) : Prop where
  rows : t.length ≤ bound m
  bits : (writeTable p t).out.length ≤ Fast820.limit p 3 3
  steps : (writeTable p t).steps ≤ Fast820.limit p 19 3
  lossless : Fast820.unpack p (writeTable p t).out = some t ↔
    ∀ e ∈ t, e.2 < 2 ^ p.fieldBits
  optimal : (p.tableUsage t).IsOptimal p.demand →
    Written p t (writeTable p t).out (writeTable p t).steps

lemma output_size (ht : t.length ≤ bound m) : OutputSize p t := by
  refine ⟨ht,?_,?_,?_,fun ho => writeTable_spec p ho ht⟩
  · rw [(writeTable_exact p t).1]
    exact output_length p ht
  · rw [writeTable_eq]
    exact emit_bound p ht
  · rw [(writeTable_exact p t).1]
    exact unpack_iff p t

theorem recover_size (b : Counts p q) (z : Extras p q)
    (hz : ∀ j, ∑ i, p.width i * z j i ≤ p.stockWidth)
    (hq : q.1.length + q.2 ≤ bound m) :
    OutputSize p (recover p q b z hz) :=
  output_size p ((recover_length p q b z hz).le.trans hq)

theorem recover_write (b : Counts p q) (z : Extras p q)
    (hz : ∀ j, ∑ i, p.width i * z j i ≤ p.stockWidth) (hq : q ∈ jobs p)
    (ho : (p.tableUsage (recover p q b z hz)).IsOptimal p.demand) :
    let r := writeTable p (recover p q b z hz)
    Written p (recover p q b z hz) r.out r.steps :=
  (recover_size p b z hz (job_bound p hq)).optimal ho

theorem call_size {e k} (h : call p q B e = some (some t,k)) (hq : q ∈ jobs p) :
    OutputSize p t :=
  output_size p ((call_length p h).le.trans (job_bound p hq))

variable (bank : Bank m) {s : Stats}

theorem tryJobs_size {l : List (Job p)} (h : tryJobs p bank B l = some (some t,s))
    (hl : l ⊆ jobs p) : OutputSize p t := by
  obtain ⟨j,hj,he⟩ := tryJobs_length p bank h
  exact output_size p (he.le.trans (job_bound p (hl hj)))

theorem bisect_size {k lo hi} (h : bisect p bank k lo hi = some (t,s)) :
    OutputSize p t := output_size p (bisect_length p bank h)

theorem solve_size (h : solve p bank = some (t,s)) :
    OutputSize p t := output_size p (solve_length p bank h)

/-- Keep solver instructions and local writing transitions separate. -/
def output : Option (BitRun.Work BitRun.Word × Stats) :=
  (solve p bank).map fun a => (writeTable p a.1,a.2)

theorem output_of_solve (hs : solve p bank = some (t,s)) :
    output p bank = some (writeTable p t,s) := by
  rw [output,hs]; rfl

theorem solve_write (ok : Certified bank) :
    ∃ t s, solve p bank = some (t,s) ∧ output p bank = some (writeTable p t,s) ∧
      Within p bank s (((goal p).log2+2)*(jobs p).length) ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand ∧
      Written p t (writeTable p t).out (writeTable p t).steps := by
  obtain ⟨u,r,hs,hw,hd,ho⟩ := solve_spec p bank ok
  exact ⟨u,r,hs,output_of_solve p bank hs,hw,hd,ho,(solve_size p bank hs).optimal ho⟩

theorem output_spec (ok : Certified bank) {r} (hr : output p bank = some (r,s)) :
    ∃ t, solve p bank = some (t,s) ∧
      Written p t r.out r.steps ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨u,r',hs,he,_,_,ho,hw⟩ := solve_write p bank ok
  rw [he] at hr
  cases hr
  exact ⟨u,hs,hw,ho⟩

/-- One bank per dimension as in fixed_call_polynomial. The writing bounds
in Written have absolute constants independent of the bank and dimension. -/
theorem fixed_write (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ t s, solve q e = some (t,s) ∧ output q e = some (writeTable q t,s) ∧
        s.calls ≤ countBound m q.fieldBits ∧ s.calls ≤ s.instructions ∧
        s.instructions ≤ P.eval q.fieldBits ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand ∧
        Written q t (writeTable q t).out (writeTable q t).steps := by
  obtain ⟨e,P,hc,h⟩ := fixed_call_polynomial m
  refine ⟨e,P,hc,fun q => ?_⟩
  obtain ⟨u,r,hs,ha,hb,hi,hd,ho⟩ := h q
  exact ⟨u,r,hs,output_of_solve q e hs,ha,hb,hi,hd,ho,(solve_size q e hs).optimal ho⟩

end CuttingStockProblem.Cells820.Writeback
