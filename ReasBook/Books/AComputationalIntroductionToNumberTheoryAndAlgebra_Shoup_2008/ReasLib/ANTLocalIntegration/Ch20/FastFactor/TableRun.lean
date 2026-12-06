/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableLoopRound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.StepBounds
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic

/-! Finite execution of the physical DDF loop. The invariant carries the
input representatives, residual, output streams, and live control registers. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open EdFComplexity Polynomial ANTLocal.Computation.FieldRAM DdfMachine DistinctDegree
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open ANTLocal.Ch20.FrobeniusTestMachine

attribute [local irreducible] run

set_option maxRecDepth 2000 in
private theorem loop_runs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (x : Input F) (e : ℕ) (f : F[X]) (fn : f ≠ 0) (w : TableLayout)
    (N : w.degree=f.natDegree) (G H : ℕ → F[X])
    (giants : ∀ j, 0 < j → j < w.m → f ∣ G j-X^(Fintype.card F^(j*w.m)))
    (babies : ∀ i, i < w.m → f ∣ H i-X^(Fintype.card F^i))
    (diff : ∀ j i, 0 < j → j < w.m → i < w.m → width (G j-H i) ≤ w.n)
    (site : ∀ u < 281, P[e+u]?=(tableLoopCode e)[u]?) :
    ∀ fuel t D, SweepLaw f D → w.degree ≤ D.k+fuel → TableReady (run P x t) e w D G H →
    ∃ ticks L, let s := run P x t
               let z := run P x (t+ticks)
               z.status=.done ∧ factorizationOutput (readOutput z) L ∧ distinctDegreeDecomposition f L ∧
               z.fieldOps ≤ s.fieldOps+fuel*((2*w.n+4)*(2*w.n)+3*w.n+1+2*w.n*w.n) ∧
               z.fieldSpace ≤ max s.fieldSpace w.cap := by
  obtain ⟨round,finish⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (tableLoopCode e).length,_ from site)
  have stopRun (fuel t : ℕ) (D : DdfState F) (v : SweepLaw f D) (sg : ¬sweepGuard D)
      (R : TableReady (run P x t) e w D G H) :
      ∃ ticks L, let s := run P x t
                 let z := run P x (t+ticks)
                 z.status=.done ∧ factorizationOutput (readOutput z) L ∧ distinctDegreeDecomposition f L ∧
                 z.fieldOps ≤ s.fieldOps+fuel*((2*w.n+4)*(2*w.n)+3*w.n+1+2*w.n*w.n) ∧
                 z.fieldSpace ≤ max s.fieldSpace w.cap := by
    obtain ⟨gSite,_⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (tableRoundCode e (e+195)).length,_ from round)
    obtain ⟨pc,live,_,fl,ops,space,regs⟩ := table_guard_run P x t e (e+195) D.f.natDegree D.k gSite
      R.pc R.live R.regs.residual R.regs.index R.regs.one
    have noGuard : ¬ 2*(D.k+1) ≤ D.f.natDegree := sg
    rw [if_neg noGuard] at pc
    have ru := R.regs.transfer (z:=run P x (t+3)) (fun j hj => regs j (by omega) (by omega))
    have st := R.stored.transfer (z:=run P x (t+3)) (fun j hj => by apply regs <;> unfold factorNatBase at hj <;> omega)
      (fun j _ => congrFun fl j)
    have hi := v.residual_degree_le fn
    have width : w.n=w.degree+1 := rfl
    rw [N] at st
    obtain ⟨vtime,done,encoded,good,op,room⟩ := table_finish_run P x (t+3) (e+195) f fn D v sg st finish pc live
      (ru.degree.trans N) ru.residual ru.zero ru.one
      (fun i h => (congrFun fl i).trans (R.banks.low i (by omega)))
    refine ⟨3+vtime,sweepOutput D,?_⟩;dsimp only;rw [←Nat.add_assoc t]
    refine ⟨done,encoded,good,?_,?_⟩
    · rw [op,ops];omega
    · rw [space,←N] at room
      exact room.trans (max_le_max_left _ (w.table_start.1.trans (w.table_start.2.1.trans w.table_start.2.2)))
  intro fuel
  induction fuel with
  | zero =>
    intro t D v endAt r
    have smaller := v.residual_degree_le fn
    have stopped : ¬sweepGuard D := by unfold sweepGuard;omega
    exact stopRun 0 t D v stopped r
  | succ fuel ih =>
    intro t D v endAt r
    by_cases test : sweepGuard D
    · obtain ⟨dt,ready,ops,space⟩ := table_round_run P x t e (e+195) f fn w N D G H v test giants babies diff round r
      obtain ⟨_,_,_,inc⟩ := sweep_step_data v
      obtain ⟨vtime,L,done,encoded,good,op,room⟩ := ih (t+dt) _ (sweep_step v) (by rw [inc];omega) ready
      refine ⟨dt+vtime,L,?_⟩;dsimp only;rw [←Nat.add_assoc t]
      refine ⟨done,encoded,good,?_,?_⟩
      · rw [Nat.succ_mul];omega
      · exact room.trans (max_le space (le_max_right _ _))
    · exact stopRun (fuel+1) t D v test r

/-- On the prepared tables and original residual, one deterministic tape
returns the compact source DDF output in at most `72 d^3` extra field
operations. High memory is bounded across the entire loop, including output. -/
theorem table_loop_run {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : DdfLoop F)
    (P : Program) (x : Input F) (t e : ℕ) (w : TableLayout) (N : w.degree=D.f.natDegree) (G H : ℕ → F[X])
    (giants : ∀ j, 0 < j → j < w.m → D.f ∣ G j-X^(Fintype.card F^(j*w.m)))
    (babies : ∀ i, i < w.m → D.f ∣ H i-X^(Fintype.card F^i))
    (diff : ∀ j i, 0 < j → j < w.m → i < w.m → width (G j-H i) ≤ w.n)
    (site : ∀ u < 281, P[e+u]?=(tableLoopCode e)[u]?) (ready : TableReady (run P x t) e w (ddfInit D) G H) :
    ∃ ticks L, let s := run P x t
               let z := run P x (t+ticks)
               z.status=.done ∧ factorizationOutput (readOutput z) L ∧ distinctDegreeDecomposition D.f L ∧
               z.fieldOps ≤ s.fieldOps+72*D.f.natDegree^3 ∧ z.fieldSpace ≤ max s.fieldSpace w.cap := by
  obtain ⟨tt,L,done,enc,good,ops,space⟩ := loop_runs P x e D.f D.monic.ne_zero w N G H giants babies diff site
    w.degree t (ddfInit D) (sweep_init D) (by simp [ddfInit]) ready
  have bound := table_steps_cost w.positive (show w.degree ≤ w.degree from le_rfl)
  rw [←N];exact ⟨tt,L,done,enc,good,ops.trans (Nat.add_le_add_left bound _),space⟩

end ANTLocal.Ch20.FastFactor
