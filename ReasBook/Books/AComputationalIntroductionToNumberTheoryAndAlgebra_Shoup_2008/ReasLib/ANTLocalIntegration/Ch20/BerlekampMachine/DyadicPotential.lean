/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Assemble
import Mathlib.Data.Nat.Size
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open ANTLocal.Ch20.Proposal.TrialAccounting
open scoped ENNReal BigOperators Classical

private theorem dyadic_mean_scale {A : Type*} (draw : PMF A) (f : A→ℝ≥0∞) (a : ℝ≥0∞) :
    mean draw (fun b => a*f b)=a*mean draw f := by
  unfold mean
  rw [←ENNReal.tsum_mul_left]
  exact tsum_congr fun b => by
    change draw b*(a*f b)=_
    ac_rfl

private theorem dyadic_mean_sum {A I : Type*} (draw : PMF A) (s : Finset I) (f : I→A→ℝ≥0∞) :
    mean draw (fun a => ∑ i ∈ s,f i a) = ∑ i ∈ s,mean draw (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean_const]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [mean_add,ih]

/-- Summing the per-pair failure probabilities bounds the expected number
of prime pairs that remain in the same block. -/
theorem mean_finset_card_le {A I : Type*} (draw : PMF A) (old : Finset I)
    (next : A→Finset I) (subset : ∀ a, next a ⊆ old) (ratio : ℝ≥0∞)
    (chance : ∀ i ∈ old, mean draw (fun a => if i∈next a then 1 else 0) ≤ ratio) :
    mean draw (fun a => ((next a).card : ℝ≥0∞)) ≤ ratio*(old.card:ℝ≥0∞) := by
  classical
  have card (a : A) : ((next a).card : ℝ≥0∞) = ∑ i∈old, if i∈next a then 1 else 0 := by
    rw [←Finset.sum_filter]
    have same : old.filter (fun i => i∈next a)=next a := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hi => ⟨subset a hi,hi⟩⟩
    rw [same]
    simp
  rw [show (fun a => ((next a).card : ℝ≥0∞))=fun a => ∑ i∈old, if i∈next a then 1 else 0 from funext card]
  rw [dyadic_mean_sum]
  calc
    _ ≤ ∑ i∈old,ratio := Finset.sum_le_sum chance
    _ = ratio*(old.card:ℝ≥0∞) := by simp [nsmul_eq_mul,mul_comm]

noncomputable def dyadicTerm (j m : ℕ) : ℝ≥0∞ :=
  min 1 ((m:ℝ≥0∞)/(2:ℝ≥0∞)^j)

/-- A finite sum of truncated linear functions of the number of unresolved
pairs. This charges constant expected progress at every positive count. -/
noncomputable def dyadicPotential (levels m : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range levels,dyadicTerm j m

theorem dyadicPotential_zero (levels : ℕ) : dyadicPotential levels 0=0 := by
  simp [dyadicPotential,dyadicTerm]

theorem dyadicPotential_le_levels (levels m : ℕ) :
    dyadicPotential levels m ≤ (levels:ℝ≥0∞) := by
  unfold dyadicPotential
  calc
    _ ≤ ∑ j ∈ Finset.range levels,(1:ℝ≥0∞) := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
    _ = (levels:ℝ≥0∞) := by simp

theorem dyadic_size_bound (r n : ℕ) (pairs : n ≤ r*r) :
    Nat.size n < 2*Nat.size r+1 := by
  have h := Nat.lt_size_self r
  have upper : n < 2^(2*Nat.size r) := calc
    _ ≤ r*r := pairs
    _ ≤ 2^(Nat.size r)*r := Nat.mul_le_mul_right _ h.le
    _ < 2^(Nat.size r)*2^(Nat.size r) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by rw [←pow_add,two_mul]
  exact Nat.lt_succ_of_le (Nat.size_le.mpr upper)

private theorem dyadic_term_mean_le_min {A : Type*} (draw : PMF A) (next : A→ℕ) (j : ℕ) :
    mean draw (fun a => dyadicTerm j (next a)) ≤
      min 1 (mean draw (fun a => (next a:ℝ≥0∞)) / (2:ℝ≥0∞)^j) := by
  apply le_min
  · calc
      _ ≤ mean draw (fun _ => 1) := mean_mono_support _ (fun _ _ => min_le_left _ _)
      _ = _ := mean_const _ _
  · calc
      _ ≤ mean draw (fun a => (next a:ℝ≥0∞)/(2:ℝ≥0∞)^j) :=
        mean_mono_support _ (fun _ _ => min_le_right _ _)
      _ = _ := by
        simpa only [div_eq_mul_inv,mul_comm] using
          dyadic_mean_scale draw (fun a => (next a:ℝ≥0∞)) (((2:ℝ≥0∞)^j)⁻¹)

private theorem dyadic_term_mean_le {A : Type*} (draw : PMF A) (next : A→ℕ) (j m : ℕ)
    (old : mean draw (fun a => (next a:ℝ≥0∞)) ≤ (m:ℝ≥0∞)) :
    mean draw (fun a => dyadicTerm j (next a)) ≤ dyadicTerm j m :=
  (dyadic_term_mean_le_min draw next j).trans
    (min_le_min_left _ (ENNReal.div_le_div_right old _))

private theorem dyadicFraction_window (m : ℕ) (positive : 0 < m) :
    (1/2:ℝ≥0∞) ≤ (m:ℝ≥0∞)/(2:ℝ≥0∞)^Nat.size m ∧
        (m:ℝ≥0∞)/(2:ℝ≥0∞)^Nat.size m ≤ 1 := by
  have small := Nat.lt_size_self m
  have atLeast : 2^(Nat.size m-1) ≤ m := Nat.lt_size.mp (by have := Nat.size_pos.mpr positive;omega)
  let x : ℝ≥0∞ := (m:ℝ≥0∞)/(2:ℝ≥0∞)^Nat.size m
  change (1/2:ℝ≥0∞) ≤ x ∧ x ≤ 1
  have xTop : x≠⊤ := ENNReal.div_ne_top (by simp) (by positivity)
  have lo : (0:ℝ) < (2:ℝ)^Nat.size m := by positivity
  have mul : (2:ℝ)^Nat.size m=2*(2:ℝ)^(Nat.size m-1) := by
    conv_lhs => rw [show Nat.size m=1+(Nat.size m-1) by have := Nat.size_pos.mpr positive;omega]
    rw [pow_add,pow_one]
  have lowerReal : (1/2:ℝ) ≤ (m:ℝ)/(2:ℝ)^Nat.size m := by
    apply (le_div_iff₀ lo).mpr
    rw [mul]
    have h : (2:ℝ)^(Nat.size m-1) ≤ (m:ℝ) := by exact_mod_cast atLeast
    linarith only [h]
  have upperReal : (m:ℝ)/(2:ℝ)^Nat.size m ≤ 1 := by
    exact (div_le_iff₀ lo).mpr (by rw [one_mul];exact_mod_cast small.le)
  refine ⟨(ENNReal.toReal_le_toReal (by simp) xTop).mp ?_,
    (ENNReal.toReal_le_toReal xTop (by simp)).mp ?_⟩
  · simpa [x,ENNReal.toReal_pow] using lowerReal
  · simpa [x,ENNReal.toReal_pow] using upperReal

private theorem dyadic_slack_le (x : ℝ≥0∞) (lo : (1/2:ℝ≥0∞) ≤ x) (hi : x ≤ 1) :
    (2/3:ℝ≥0∞)*x+1/6 ≤ x := by
  have top : x≠⊤ := ne_top_of_le_ne_top (by simp) hi
  have scaleTop : (2/3:ℝ≥0∞)*x≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by norm_num)) top
  refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨scaleTop,by simp⟩) top).mp ?_
  rw [ENNReal.toReal_add scaleTop (by simp),ENNReal.toReal_mul]
  have low := ENNReal.toReal_mono top lo
  norm_num [ENNReal.toReal_div] at low ⊢
  linarith only [low]

theorem dyadicPotential_mean_drop {A : Type*} (draw : PMF A) (next : A→ℕ) (levels m : ℕ)
    (positive : 0 < m) (inRange : Nat.size m < levels)
    (contract : mean draw (fun a => (next a:ℝ≥0∞)) ≤ (2/3:ℝ≥0∞)*(m:ℝ≥0∞)) :
    mean draw (fun a => dyadicPotential levels (next a)) + (1/6:ℝ≥0∞) ≤ dyadicPotential levels m := by
  let j := Nat.size m
  let S := Finset.range levels
  let averages (i : ℕ) := mean draw (fun a => dyadicTerm i (next a))
  let old (i : ℕ) := dyadicTerm i m
  have hj : j∈S := Finset.mem_range.mpr inRange
  have scaleLe : (2/3:ℝ≥0∞) ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
  have countLe : mean draw (fun a => (next a:ℝ≥0∞)) ≤ (m:ℝ≥0∞) :=
    contract.trans (by simpa only [one_mul] using mul_le_mul_right' scaleLe (m:ℝ≥0∞))
  have each (i : ℕ) : averages i ≤ old i := dyadic_term_mean_le draw next _ _ countLe
  have one : averages j + (1/6:ℝ≥0∞) ≤ old j := by
    let x := (m:ℝ≥0∞)/(2:ℝ≥0∞)^j
    have win : (1/2:ℝ≥0∞) ≤ x ∧ x ≤ 1 := dyadicFraction_window m positive
    have same : old j=x := min_eq_right win.2
    have sm : averages j ≤ (2/3:ℝ≥0∞)*x := by
      calc
        _ ≤ mean draw (fun a => (next a:ℝ≥0∞)) / (2:ℝ≥0∞)^j :=
          (dyadic_term_mean_le_min draw next j).trans (min_le_right _ _)
        _ ≤ ((2/3:ℝ≥0∞)*(m:ℝ≥0∞))/(2:ℝ≥0∞)^j := ENNReal.div_le_div_right contract _
        _ = _ := by simp [x,div_eq_mul_inv,mul_assoc]
    rw [same]
    exact (add_le_add sm le_rfl).trans (dyadic_slack_le x win.1 win.2)
  have eqMean : mean draw (fun a => dyadicPotential levels (next a)) = ∑ i∈S,averages i := by
    unfold dyadicPotential
    exact dyadic_mean_sum draw S (fun i a => dyadicTerm i (next a))
  rw [eqMean,←Finset.sum_erase_add _ averages hj,add_assoc]
  change _ ≤ ∑ i∈S,old i
  rw [←Finset.sum_erase_add _ old hj]
  exact add_le_add (Finset.sum_le_sum (fun i _ => each i)) one

/-- An instruction stream with a bounded charge per active pass and
contracting unresolved pairs fits a logarithmic initial energy budget. -/
theorem dyadic_budget_drift {A : Type*} (draw : PMF A) (next : A→ℕ) (spent : A→ℝ≥0∞)
    (levels m : ℕ) (base rate : ℝ≥0∞) (positive : 0 < m) (inRange : Nat.size m < levels)
    (contract : mean draw (fun a => (next a:ℝ≥0∞)) ≤ (2/3:ℝ≥0∞)*(m:ℝ≥0∞))
    (bounded : ∀ a, spent a ≤ base+rate) :
    mean draw (fun a => spent a+6*rate*dyadicPotential levels (next a)) ≤
      base+6*rate*dyadicPotential levels m := by
  let E := mean draw (fun a => dyadicPotential levels (next a))
  let K := (6:ℝ≥0∞)*rate
  have step := dyadicPotential_mean_drop draw next levels m positive inRange contract
  have charge : mean draw spent ≤ base+rate :=
    (mean_mono_support _ (fun a _ => bounded a)).trans_eq (mean_const _ _)
  rw [mean_add,dyadic_mean_scale]
  change mean draw spent+K*E ≤ base+K*dyadicPotential levels m
  have reimburse : K*(1/6:ℝ≥0∞)=rate := by
    calc
      _ = ((6:ℝ≥0∞)*(1/6))*rate := by dsimp [K];ac_rfl
      _ = _ := by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num),one_mul]
  calc
    _ ≤ base+rate+K*E := add_le_add charge le_rfl
    _ = base+K*(E+1/6) := by rw [mul_add,reimburse];ac_rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left' step _)

end ANTLocal.Ch20.Berlekamp.B2Machine
end
