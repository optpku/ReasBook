/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFUniformRejection
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
namespace ANTLocal.Ch15.SEFCheckpoints
open ANTLocal.RandomIntRAM
attribute [local instance] Classical.propDecidable

/-- Accepted shifts have different fixed-shift retry times. Averaging the
continuation over the actually accepted shifts avoids an incorrect
worst-case smoothness estimate for a single square coset. -/
theorem weighted_rejection_time {X:Type*} (P:Program) (no:NoOracle P) (p:PMF X) (A:Set X)
    (Ready:State→Prop) (L:ℝ≥0∞) (H:X→ℝ≥0∞) (certify:∀s,Ready s→Attempt P p s)
    (retry:∀s (hs:Ready s) x,x∉A→Ready ((certify s hs).finish x))
    (ticks:∀s (hs:Ready s) x,clockValue ((certify s hs).finish x)≤clockValue s+L)
    (boundary:∀s (hs:Ready s) x,x∈A→potential P clockValue ((certify s hs).finish x)≤clockValue ((certify s hs).finish x)+H x):
    ∀s,Ready s→potential P clockValue s≤clockValue s+L/(1-rejectMass p A)+acceptedMean p A H/(1-rejectMass p A) := by
  let r:=rejectMass p A
  let b:=L+acceptedMean p A H
  let T:ℝ≥0∞:=∑'n:ℕ,r^n*b
  have fixed:T=b+r*T:=by
    dsimp only [T]
    conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [pow_zero,one_mul,pow_succ]
    congr 1;rw [←ENNReal.tsum_mul_left];congr 1;funext i;ac_rfl
  have upper:∀s,Ready s→potential P clockValue s≤clockValue s+T:=by
    refine rejection_potential_upper P p A Ready (fun s=>clockValue s+T)
      (fun s x=>clockValue s+L+H x) clockValue (clock_progress P no) ?_ certify retry ?_ ?_
    · intro s hs;exact le_self_add
    · intro s hs x hx;exact (boundary s hs x hx).trans (add_le_add (ticks s hs x) le_rfl)
    · intro s hs
      calc
        _ ≤ mean p (fun x=>(clockValue s+L)+(if x∈A then H x else T)):=by
          apply mean_mono;intro x;split
          · exact le_rfl
          · exact add_le_add (ticks s hs x) le_rfl
        _ = clockValue s+L+(acceptedMean p A H+r*T):=by rw [mean_add,mean_const,split_mean]
        _ = clockValue s+T:=by rw [←add_assoc,add_assoc (clockValue s) L,add_assoc,←fixed]
  have series:T=b/(1-r):=by
    dsimp only [T];rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,div_eq_mul_inv,mul_comm]
  intro s hs
  simpa only [series,b,r,div_eq_mul_inv,add_mul,add_assoc] using upper s hs
end ANTLocal.Ch15.SEFCheckpoints
