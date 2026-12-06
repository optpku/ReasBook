/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SweepComparison
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic.Linarith

/-! The DDF sweep of Exercise 20.13(c). The loop reads two table entries
per tested degree and performs a gcd and exact quotient on its live residual.
The correctness proof uses the source loop only as an invariant. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial EdFComplexity DistinctDegree
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A table step needs only the live residual, the output already written,
and the degree index. It performs no Frobenius powering. -/
noncomputable def tableSweep (giant baby : ℕ → F[X]) (m : ℕ) :
    ℕ → ℕ → F[X] → List (F[X] × ℕ) → List (F[X] × ℕ)
  | 0, _, g, acc => if g=1 then acc else acc++[(g,g.natDegree)]
  | fuel+1, k, g, acc =>
    if 2*(k+1) ≤ g.natDegree then
      let h := gcd g (giant (giantIndex m (k+1)) - baby (babyIndex m (k+1)))
      tableSweep giant baby m fuel (k+1) (g /ₘ h)
        (acc ++ (if h=1 then [] else [(h,k+1)]))
    else if g=1 then acc else acc++[(g,g.natDegree)]

/-- The source's reduced power test and the raw Frobenius test agree on
the current residual. -/
private theorem reduced_test {f : F[X]} {s : DdfState F} (valid : SweepLaw f s) :
    gcd s.f (X^(Fintype.card F^(s.k+1))-X) =
       gcd s.f (advancePower (Fintype.card F) s.f s.h-X) := by
  let q := Fintype.card F
  have reduced : AdjoinRoot.mk s.f (advancePower q s.f s.h) =
      AdjoinRoot.mk s.f (X^(q^(s.k+1))) := by
    calc
      _ = AdjoinRoot.mk s.f (s.h^q) :=
        AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
      _ = _ := by rw [map_pow, valid.power_law, ← map_pow, ← pow_mul, pow_succ]
  apply Eq.symm
  apply gcd_eq_of_dvd_sub_right
  simpa only [sub_sub_sub_cancel_right] using AdjoinRoot.mk_eq_mk.mp reduced

private theorem sweep_correct_from {f : F[X]} (fn : f ≠ 0)
    (giant baby : ℕ → F[X]) {m : ℕ} (hm : 0 < m)
    (covered : f.natDegree ≤ (m-1)*m)
    (giantTable : ∀ j, 0 < j → j < m → f ∣ giant j-X^(Fintype.card F^(j*m)))
    (babyTable : ∀ i, i < m → f ∣ baby i-X^(Fintype.card F^i)) :
    ∀ fuel (s : DdfState F), SweepLaw f s → f.natDegree ≤ s.k+fuel →
       distinctDegreeDecomposition f (tableSweep giant baby m fuel s.k s.f s.L) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s valid bounded
    have small := valid.residual_degree_le fn
    have stop : ¬ sweepGuard s := by unfold sweepGuard; omega
    exact (sweep_finish valid stop).2.1
  | succ fuel ih =>
    intro s valid bounded
    by_cases guard : 2*(s.k+1) ≤ s.f.natDegree
    · have small := valid.residual_degree_le fn
      have mem : s.k+1 ≤ (m-1)*m := by omega
      have lookup := (sweep_table_lookup giant baby hm (Nat.succ_pos s.k) mem
        valid.residual_dvd valid.squarefree giantTable babyTable).trans (reduced_test valid)
      obtain ⟨nextF,nextL,_,nextK⟩ := sweep_step_data valid
      have next := sweep_step valid
      have depth : f.natDegree ≤ (ddfStep (Fintype.card F) s).k+fuel := by
        rw [nextK]; omega
      have result := ih _ next depth
      rw [nextK,nextF,nextL] at result
      simpa only [tableSweep, if_pos guard, lookup] using result
    · have stop : ¬ sweepGuard s := guard
      simpa only [tableSweep, if_neg guard, sweepOutput] using (sweep_finish valid stop).2.1

/-- Starting at degree one and the original square-free input, the table
sweep emits exactly one block per occurring irreducible degree. -/
theorem tableSweep_correct (D : DdfLoop F) (giant baby : ℕ → F[X]) {m : ℕ}
    (hm : 0 < m) (covered : D.f.natDegree ≤ (m-1)*m)
    (giantTable : ∀ j, 0 < j → j < m → D.f ∣ giant j-X^(Fintype.card F^(j*m)))
    (babyTable : ∀ i, i < m → D.f ∣ baby i-X^(Fintype.card F^i)) :
    distinctDegreeDecomposition D.f (tableSweep giant baby m D.f.natDegree 0 D.f []) :=
  sweep_correct_from D.monic.ne_zero giant baby hm covered giantTable babyTable _
    (ddfInit D) (sweep_init D) (by simp [ddfInit])

/-- One choice of table length covers all tested degrees and is at most
twice the source's `sqrt d + 1` scale. -/
theorem sqrt_table_length (d : ℕ) :
    let m := Nat.sqrt d+2
    0 < m ∧ d ≤ (m-1)*m ∧ m ≤ 2*(Nat.sqrt d+1) := by
  have h := Nat.lt_succ_sqrt d
  dsimp
  refine ⟨by omega,?_,by omega⟩
  nlinarith

end ANTLocal.Ch20.FastFactor
