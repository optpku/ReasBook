/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.SfdDdf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfFullSweepLower
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Assemble
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation FieldRAM EdFComplexity DistinctDegree DdfMachine
open scoped ENNReal

/-- The shortened DDF loop executes exactly the first floor(d/2) active
guards on an irreducible. Each one charges a genuine dense modular power. -/
theorem ddf_irreducible_cost {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : DdfLoop F)
    (ir : Irreducible D.f) (large : 2≤D.f.natDegree) (fuel : ℕ)
    (halt : (run ddfProgram (polynomialInput [Fintype.card F] [D.f]) fuel).status=.done) :
    D.f.natDegree^3*Nat.size (Fintype.card F) ≤
      (run ddfProgram (polynomialInput [Fintype.card F] [D.f]) fuel).fieldOps := by
  let d:=D.f.natDegree
  let q:=Fintype.card F
  let I:=polynomialInput [q] [D.f]
  have work (j : ℕ) (hj : j≤d/2) : ∃ t,
      DdfReady (run ddfProgram I t) d (ddfRun q D j) ∧
        j*(Nat.size q*(8*d*d))≤(run ddfProgram I t).fieldOps := by
    induction j with
    | zero => exact ⟨12,(ddfFixedCode_initial ddfTail D).1,by simp⟩
    | succ j ih =>
      obtain ⟨t,ready,used⟩:=ih (by omega)
      have jl : j<D.f.natDegree := by change j<d;omega
      obtain ⟨res,index,law⟩:=DdfFullSweepLower.irreducible_before_last D ir j jl
      have active : sweepGuard (ddfRun q D j) := by
        unfold sweepGuard
        rw [res,index]
        change 2*(j+1)≤d
        omega
      obtain ⟨h,lo,next,_⟩:=ddfProgram_next_measured I D.f D.monic.ne_zero _ t ready law active
      have nz : (ddfRun q D j).f≠1 := res ▸ ir.ne_one
      have advance : ddfRun q D (j+1)=ddfStep q (ddfRun q D j) := by
        unfold ddfRun
        rw [Function.iterate_succ_apply']
        change (if (ddfRun q D j).f=1 then _ else _)=_
        rw [if_neg nz]
        rfl
      refine ⟨t+h,advance.symm ▸ next,?_⟩
      rw [res] at lo
      change (run ddfProgram I t).fieldOps+Nat.size q*(8*d*d) ≤ _ at lo
      exact (Nat.succ_mul j _ ▸ Nat.add_le_add_right used _).trans lo
  obtain ⟨time,ready,used⟩:=work (d/2) le_rfl
  have fd : fuel≥time := by
    by_contra! before
    have stable (i : ℕ) : (run ddfProgram I (fuel+i)).status=.done := by
      induction i with
      | zero => exact halt
      | succ i ih => rw [Nat.add_succ,run,step,if_pos (by rw [ih];decide)];exact ih
    have done_:=stable (time-fuel)
    rw [Nat.add_sub_of_le before.le,ready.live] at done_
    contradiction
  have bound : d≤8*(d/2) := by change 2≤d at large;omega
  calc
    d^3*Nat.size q = d*(d*d*Nat.size q) := by ring
    _ ≤ (8*(d/2))*(d*d*Nat.size q) := Nat.mul_le_mul_right _ bound
    _ = d/2*(Nat.size q*(8*d*d)) := by ring
    _ ≤ _ := used.trans (run_charge_mono ddfProgram I fd)

open ANTLocal.Ch19 EDFMachine EDFAccounting Berlekamp.Handoff Proposal Proposal.TrialAccounting
/-- The deterministic work before the first random draw already enforces
the published cubic lower bound on the same physical program. -/
theorem prefix_lower {F : Type*} [Field F] [Fintype F] {P : EDFMachine.Program}
    {f : F[X]} {C e go ret a b fuel : ℕ} {s z : EDFMachine.State F} {blocks bands : List (F[X]×ℕ)}
    (h : SfdDdfResult f C e go ret s z blocks bands fuel) (mon : f.Monic) (ir : Irreducible f)
    (large : 2≤f.natDegree)
    (head : DetPath P (initial (polynomialInput [Fintype.card F] [f])) s a) (ddf : DetPath P s z b) :
    (f.natDegree^3*Nat.size (Fintype.card F):ℕ) ≤
      RandomFieldRAM.expectedFieldOps P (polynomialInput [Fintype.card F] [f]) := by
  classical
  let I:=polynomialInput [Fintype.card F] [f]
  have spec:=radical_spec blocks h.sfd (by omega : 0<f.natDegree)
  have same:squarefreeProduct blocks=f:=eq_of_monic_of_dvd_of_natDegree_le mon spec.1
    ((spec.2.2.2.2 f ir).mpr dvd_rfl) spec.2.2.2.1
  let D:DdfLoop F:=⟨f,mon,same ▸ spec.2.1,by omega⟩
  have ran:=h.done_
  rw [same] at ran
  have lower:=ddf_irreducible_cost D ir large fuel ran
  have charge:=h.bank.cost
  rw [same] at charge
  change z.fieldOps=(run ddfProgram I fuel).fieldOps+s.fieldOps at charge
  have nbound : f.natDegree^3*Nat.size (Fintype.card F)≤z.fieldOps :=
    lower.trans (charge ▸ Nat.le_add_right _ _)
  have pure : countedRandomRun P I (a+b)=PMF.pure (z,0) := by
    rw [←countedPrefix_initial]
    exact (head.trans ddf).counted 0
  have actual : RandomFieldRAM.run P I (a+b)=PMF.pure z := by
    rw [←erase_counted_run,pure,PMF.pure_map]
  calc
    (f.natDegree^3*Nat.size (Fintype.card F):ℕ) ≤ (z.fieldOps:ℝ≥0∞) := by exact_mod_cast nbound
    _ = mean (RandomFieldRAM.run P I (a+b)) (fun x => (x.fieldOps:ℝ≥0∞)) := by rw [actual,mean_pure]
    _ ≤ _ := le_iSup (fun n => mean (RandomFieldRAM.run P I n) (fun x => (x.fieldOps:ℝ≥0∞))) (a+b)
end ANTLocal.Ch20.CantorZassenhaus
