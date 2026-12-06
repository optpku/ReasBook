/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Assemble
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.NormNum

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open ANTLocal.Ch20.Proposal.TrialAccounting
open scoped ENNReal

theorem mean_scale {A : Type*} (draw : PMF A) (f : A → ℝ≥0∞) (c : ℝ≥0∞) :
    mean draw (fun a => c*f a)=c*mean draw f := by
  unfold mean
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (fun a => by
    change draw a*(c*f a)=_
    ac_rfl)

theorem fiveNinths_le_twoThirds : (5/9:ℝ≥0∞) ≤ 2/3 := by
  have h : (5/9:ℝ) ≤ 2/3 := by norm_num
  have e := ENNReal.ofReal_le_ofReal h
  simpa [ENNReal.ofReal_div_of_pos] using e

theorem budget_drift {A : Type*} (draw : PMF A) (good : A→Prop)
    [DecidablePred good] (spent : A→ℝ≥0∞) (remaining : A→ℕ) (rem : ℕ)
    (base rate : ℝ≥0∞) (positive : 0 < rem)
    (bounded : ∀ a, spent a ≤ base+rate)
    (remain : ∀ a, remaining a ≤ rem)
    (smaller : ∀ a, good a → remaining a < rem)
    (failure : mean draw (fun a => if good a then 0 else 1) ≤ (2/3:ℝ≥0∞)) :
    mean draw (fun a => spent a+3*rate*(remaining a:ℝ≥0∞)) ≤ base+3*rate*(rem:ℝ≥0∞) := by
  let K := 3*rate
  let lower := base+rate+K*((rem-1:ℕ):ℝ≥0∞)
  let lost (a : A) : ℝ≥0∞ := if good a then 0 else 1
  have remEq : (rem:ℝ≥0∞)=((rem-1:ℕ):ℝ≥0∞)+1 := by
    exact_mod_cast (show rem=(rem-1)+1 by omega)
  have goodLocal (a : A) (success : good a) :
      spent a+K*(remaining a:ℝ≥0∞) ≤ lower+K*lost a := by
    have step : remaining a ≤ rem-1 := by have := smaller a success; omega
    simp only [lost,if_pos success,mul_zero,add_zero,lower]
    gcongr
    exact bounded a
  have badLocal (a : A) (fail : ¬good a) :
      spent a+K*(remaining a:ℝ≥0∞) ≤ lower+K*lost a := by
    have le := add_le_add (bounded a)
      (mul_le_mul_left' (show (remaining a:ℝ≥0∞)≤(rem:ℝ≥0∞) by exact_mod_cast remain a) K)
    refine le.trans (le_of_eq ?_)
    unfold lower lost
    rw [if_neg fail,mul_one,remEq,mul_add,mul_one,add_assoc]
    simp only [add_assoc]
  calc
    _ ≤ mean draw (fun a => lower+K*lost a) := mean_mono_support _ (fun a _ => by
      by_cases h : good a
      · exact goodLocal a h
      · exact badLocal a h)
    _ = lower+K*mean draw lost := by rw [mean_add,mean_const,mean_scale]
    _ ≤ lower+K*(2/3) := by gcongr
    _ = _ := by
      have cancel : (3:ℝ≥0∞)*(2/3)=2 :=
        ENNReal.mul_div_cancel (by norm_num) (by norm_num)
      have combo : K*(2/3) = 2*rate := by
        calc
          _ = (3*(2/3))*rate := by dsimp [K]; ac_rfl
          _ = _ := by rw [cancel]
      rw [combo,remEq,mul_add,mul_one]
      unfold lower K
      have three : (1+2:ℝ≥0∞)=3 := by norm_num
      calc
        _ = base+3*rate*↑(rem-1)+(1*rate+2*rate) := by simp only [one_mul]; ac_rfl
        _ = _ := by rw [←add_mul,three]; ac_rfl

end ANTLocal.Ch20.Berlekamp.B2Machine
end
