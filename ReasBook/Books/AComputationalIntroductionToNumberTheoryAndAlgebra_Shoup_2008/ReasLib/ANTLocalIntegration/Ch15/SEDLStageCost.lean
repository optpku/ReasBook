/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLColdTrial
import Mathlib.Tactic

/-! Uniform per-attempt time for recurrence and for the probability clock. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open AKS.IntProgram.Cyclic
open ANTLocal.Ch15.SEDLTrialMachine

theorem power_cost_mono {w l L l' L' : ℕ} (a : l≤l') (b : L≤L') : powerCost w l L ≤ powerCost w l' L' := by
  unfold powerCost exponentCoreTicks
  gcongr

theorem trial_steps_bound {w k la lb lc eu ev ell s v : ℕ}
    (a : la≤2*w) (b : lb≤2*w) (c : lc≤2*w) (e : eu≤w) (f : ev≤w) (g : ell≤w)
    (short : s≤w) (long : v≤w) :
    (20+(4*(s+(s+v))+1)+(9+14*s+14*v)) + (30144+6006*w+
      (trialSteps w k la lb lc eu ev ell+(43+80*(k+1)*(w+1)))) ≤ 40000*(k+1)*(w+1)^3 := by
  have p1 := power_cost_mono (w:=w) a e
  have p2 := power_cost_mono (w:=w) b f
  have p3 := power_cost_mono (w:=w) c g
  unfold trialSteps
  calc
    _ ≤ (20+(4*(w+(w+w))+1)+(9+14*w+14*w)) + (30144+6006*w+
      (((powerCost w (2*w) w+powerCost w (2*w) w+powerCost w (2*w) w)+2*(7+SEFProduct.productTicks w)+scanCost w k)+(43+80*(k+1)*(w+1)))) := by omega
    _ ≤ _ := by
      unfold powerCost exponentCoreTicks exponentRoundTicks productTicks vectorMoveTicks convolutionTicks
        addressedTicks SEFProduct.productTicks coefficientTicks vectorCells scanCost
      ring_nf
      omega

end ANTLocal.Ch15.SEDLRowPack
