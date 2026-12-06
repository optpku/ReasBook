/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SampledFastTrial
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation EDFMachine CantorZassenhaus

private theorem cycle_fee_bound (k : SegmentKind) (d : ℕ) (hd : 0 < d) :
    cycleFee k d (d.sqrt+1) ≤ 24*d^2*(d.sqrt+1) := by
  let h := d.sqrt+1
  have lim : h ≤ 2*d := by dsimp only [h];have := Nat.sqrt_le_self d;omega
  have scaled := Nat.mul_le_mul_left (4*d*h) lim
  have unit : 4*d*d ≤ 4*d*d*h := Nat.le_mul_of_pos_right _ (by dsimp only [h];omega)
  have join : segmentJoinFee k d ≤ 4*d*d := by
    cases k with
    | trace => change 2*d ≤ 4*d*d;nlinarith
    | norm => rfl
  change 4*d*d*h + 2*(h*(4*d*d+2*d*h))+segmentJoinFee k d ≤ 24*d^2*h
  nlinarith only [scaled,unit,join]

/-- Includes the d independent field draws, both exponentiation stages and all
binary composition merges. D is the degree of the initial equal-degree band. -/
theorem sampled_trial_budget {F : Type*} [Field F] [Fintype F] (odd : Bool)
    (mode : if odd then 2 < ringChar F else ringChar F=2) (k d D : ℕ)
    (hk : 0 < k) (active : k < d) (bound : d ≤ D) :
    trialCost odd d k (Fintype.card F) (fieldWidth F)+d ≤
      1024*(k.size*(D.sqrt+1)+(Fintype.card F).size)*d^2 := by
  let q := Fintype.card F
  let w := fieldWidth F
  let h := d.sqrt+1
  let H := D.sqrt+1
  have hd : 0 < d := by omega
  have sqrtBound : h ≤ H := Nat.add_le_add_right (Nat.sqrt_le_sqrt bound) 1
  have relative : k.size*(2*cycleFee (trialKind odd) d h) ≤ 48*d^2*(k.size*H) := by
    calc
      _ ≤ k.size*(2*(24*d^2*h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cycle_fee_bound _ d hd))
      _ = (48*d^2*k.size)*h := by ring
      _ ≤ (48*d^2*k.size)*H := Nat.mul_le_mul_left _ sqrtBound
      _ = _ := by ring
  have tail : traceTrialBudget d (if odd then oddSteps q 1 else w)+d ≤ 141*d^2*q.size := by
    cases odd with
    | false =>
      have wp : 0 < w := (EqualDegreeOutput.characteristicTwo_width (F:=F) (show ringChar F=2 from mode)).1
      have ws : w ≤ q.size := Nat.sub_le ..
      exact (traceTrialBudget_counted_le d w hd wp).trans (by
        have scale := Nat.mul_le_mul_left (47*d^2) ws
        nlinarith only [scale,Nat.zero_le (d^2*q.size)])
    | true =>
      have odd := FiniteField.odd_card_of_char_ne_two (F:=F) (show 2 < ringChar F from mode).ne'
      have gt := Fintype.one_lt_card (α:=F)
      have three : 3 ≤ q := by change 3 ≤ Fintype.card F;omega
      simpa only [if_true,one_mul] using trial_charge q 1 d three (by decide) hd
  change q.size*(8*d*d)+k.size*(2*cycleFee (trialKind odd) d h)+
    traceTrialBudget d (if odd then oddSteps q 1 else w)+d ≤ 1024*(k.size*H+q.size)*d^2
  nlinarith only [relative,tail,Nat.zero_le (d^2*q.size),Nat.zero_le (d^2*(k.size*H))]

/-- Peak field memory, including the untouched queue of the original band. -/
theorem sampled_trial_space (d D : ℕ) (hd : 0 < d) (bound : d ≤ D) :
    trialSpace (D+1) d ≤ 1024*D*(D.sqrt+1) := by
  let h := d.sqrt+1
  let H := D.sqrt+1
  have sq : h*h ≤ 4*d := by
    dsimp only [h];nlinarith [Nat.sqrt_le d,Nat.sqrt_le_self d]
  have width : h ≤ H := Nat.add_le_add_right (Nat.sqrt_le_sqrt bound) 1
  have rectangle : h*d ≤ D*H := (Nat.mul_le_mul width bound).trans_eq (Nat.mul_comm _ _)
  have one : D ≤ D*H := Nat.le_mul_of_pos_right _ (by dsimp only [H];omega)
  change 162*(D+1)+9*d+4+h*d+8*(h*h)+1 ≤ 1024*D*H
  nlinarith only [sq,rectangle,one,bound,hd]

end ANTLocal.Ch20.FastFactor
end
