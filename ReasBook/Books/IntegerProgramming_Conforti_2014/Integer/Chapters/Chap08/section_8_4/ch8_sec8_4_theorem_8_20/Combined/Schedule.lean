/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.Output
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Visits

namespace CuttingStockProblem.Cells820.Combined
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

theorem path_eq (l : List (Job p)) (n lo hi : ℕ) :
    Control.path p bank l n lo hi = Transfer.bisect p bank l n lo hi := by
  induction n generalizing lo hi with
  | zero => rfl
  | succ n ih =>
    simp only [Control.path,Transfer.bisect,ih]
    rcases tryJobs p bank ((lo+hi)/2) l with _|⟨(_|_),_⟩ <;> rfl

def schedule : Option (p.Table × Windows.Bill × Control.Bill) := do
  let (L,b) ← Windows.generate p (bank (Windows.slot m))
  let (some t,s) ← Control.execute p (Control.deck bank) (List.ofFn p.demand)
    (Transfer.jobs p L) | none
  return (t,b,s)

noncomputable def scheduledBound : Polynomial ℕ :=
  Windows.billPoly m (bank (Windows.slot m)) + Control.budget bank (sizePoly m) (countPoly m)

/-- The controller includes the search kernel instructions in its bill.
The term for the generator is disjoint from this bill. -/
def scheduledCost (b : Windows.Bill) (s : Control.Bill) :=
  (b.sent + b.received + b.instructions) + (s.localSteps + s.solver.instructions)

structure Receipt (L : p.Plan) (t : p.Table) (b : Windows.Bill) (s : Control.Bill) : Prop where
  generated : Windows.generate p (bank (Windows.slot m)) = some (L,b)
  scheduled : Control.execute p (Control.deck bank) (List.ofFn p.demand)
    (Transfer.jobs p L) = some (some t,s)
  found : Transfer.solve p bank L = some (t,s.solver)
  visits : Control.CoversBill p bank (Transfer.jobs p L) s
  calls : s.solver.calls ≤ countBound m p.fieldBits
  cost : scheduledCost b s ≤ (scheduledBound bank).eval p.fieldBits
  exactSupply : ExactDemand p.demand (p.tableUsage t)
  optimal : (p.tableUsage t).IsOptimal p.demand

theorem schedule_spec (ok : Certified bank) :
    ∃ t b s, schedule p bank = some (t,b,s) ∧ run p bank = some (t,b,s.solver) ∧
      ∃ L, Receipt p bank L t b s := by
  obtain ⟨L,b,hg,cover,hlen,_,_,hm⟩ := Windows.generate_spec p _ (ok (Windows.slot m))
  have hd : Control.Sized p (Transfer.jobs p L) :=
    fun _ hj => (Transfer.fits p L hj).1
  have hn : Control.rounds p * (Transfer.jobs p L).length ≤ countBound m p.fieldBits :=
    (Transfer.calls_bound p L).trans (Transfer.calls_mono _ _ hlen)
  obtain ⟨a,s,hs,hp,hc,_,hw⟩ :=
    Control.bounded p bank ok (sizePoly m) (countPoly m) p.fieldBits le_rfl
      (Transfer.jobs p L) hd
      (by rw [poly_size]; exact fun _ hj _ hb => Transfer.payload_bound p (Transfer.fits p L hj) hb)
      (by rw [poly_count]; exact hn)
  rw [path_eq] at hp
  change Transfer.solve p bank L = _ at hp
  obtain ⟨t,u,hu,_,he,ho⟩ := Transfer.solve_spec p bank L cover ok
  rw [hu] at hp
  cases a with
  | none => contradiction
  | some a =>
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    refine ⟨t,b,s,by simp [schedule,hg,hs],by simp [run,hg,hu],L,
      hg,hs,hu,Control.execute_visits p bank ok _ hd hs,hc.trans hn,?_,he,ho⟩
    rw [scheduledBound,eval_add]
    exact Nat.add_le_add (Windows.measured_le p _ _ hm).2.2.2 hw

end CuttingStockProblem.Cells820.Combined
