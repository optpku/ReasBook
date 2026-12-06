/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Proposition_21_3_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
import Mathlib.Data.ZMod.Units

@[expose] public section
namespace AKS.IntProgram

theorem selected_uniform_bound :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ n, 1 < n → aksAdmissibleR n ≤ A * n.size^5 := by
  obtain ⟨C,hC⟩ := exists_lePrime_le_mul_size_sq
  refine ⟨26*C+1,by omega,?_⟩
  intro n hn
  let L := n.size
  have hL : 0 < L := Nat.size_pos.mpr (by omega)
  have hpos : 0 < degreeBound n := by change 0 < 4*L^2;positivity
  obtain ⟨q,hq,bound⟩ := hC n (degreeBound n) hn hpos
  obtain ⟨prime,_,cop,ord⟩ := (isAdmissiblePrime_iff _ _ _).mp hq
  have minimal := (aksAdmissibleR_spec n hn).2.2.2 q prime.one_lt
    ((isAdmissible_iff n q).mpr (Or.inr ⟨cop,ord⟩))
  have hd : degreeBound n+1 ≤ 5*L^2 := by
    change 4*L^2+1 ≤ 5*L^2
    have : 0 < L^2 := by positivity
    omega
  have hC' : C ≤ C*L^5 := by
    have H : 1 ≤ L^5 := Nat.succ_le_of_lt (by positivity)
    simpa using Nat.mul_le_mul_left C H
  calc
    _ ≤ C+C*L*(degreeBound n+1)^2 := minimal.trans bound
    _ ≤ C*L^5+C*L*(5*L^2)^2 := Nat.add_le_add hC'
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2))
    _ = 26*C*L^5 := by ring
    _ ≤ (26*C+1)*L^5 := Nat.mul_le_mul_right _ (by omega)

theorem degree_lt_selected_of_coprime {n : ℕ} (hn : 1 < n)
    (cop : n.Coprime (aksAdmissibleR n)) : degreeBound n < aksAdmissibleR n := by
  let r := aksAdmissibleR n
  have hr : 1 < r := (aksAdmissibleR_spec n hn).1
  letI : NeZero r := ⟨by omega⟩
  have h := (isAdmissible_iff n r).mp (aksAdmissibleR_spec n hn).2.2.1
  obtain bad|⟨hc,large⟩ := h
  · have mem : n.gcd r=1 := cop
    omega
  · have orderCap : orderOf (ZMod.unitOfCoprime n hc) ≤ Fintype.card (ZMod r)ˣ :=
      orderOf_le_card_univ
    have inj : Function.Injective (fun u : (ZMod r)ˣ => (u : ZMod r)) :=
      fun _ _ hx => Units.ext hx
    have cardCap := Fintype.card_le_of_injective _ inj
    rw [ZMod.card] at cardCap
    exact large.trans_le (orderCap.trans cardCap)

theorem trial_bound_le_selected {n : ℕ} (hn : 1<n)
    (cop : n.Coprime (aksAdmissibleR n)) :
    aksLoopBound n (aksAdmissibleR n) ≤ aksAdmissibleR n := by
  let r := aksAdmissibleR n
  let L := n.size
  let k := r.sqrt
  have large : 4*L^2 < r := degree_lt_selected_of_coprime hn cop
  have small : k*k ≤ r := Nat.sqrt_le _
  have bound : 2*L ≤ k := by
    apply Nat.le_sqrt.mpr
    nlinarith only [large]
  have strict : 2*L*k < r := by
    rcases eq_or_lt_of_le bound with he|hl
    · rw [← he]
      nlinarith only [large]
    · have hk : 0 < k := by omega
      exact (Nat.mul_lt_mul_of_pos_right hl hk).trans_le small
  change 2*L*k+1 ≤ r
  omega

theorem trial_bound_lt_input {n : ℕ} (hn : 1<n) (different : aksAdmissibleR n ≠ n)
    (cop : n.Coprime (aksAdmissibleR n)) :
    aksLoopBound n (aksAdmissibleR n)<n :=
  (trial_bound_le_selected hn cop).trans_lt
    (lt_of_le_of_ne (aksAdmissibleR_spec n hn).2.1 different)

open scoped Classical in
theorem aks_on_nonPower {n : ℕ} (hpow : ¬ n.IsPerfectPower) :
    aks n = if aksAdmissibleR n=n then true
      else if n.gcd (aksAdmissibleR n) > 1 then false
      else decide (∀ j ∈ Finset.Icc 1 (aksLoopBound n (aksAdmissibleR n)),
        aksCongruence n (aksAdmissibleR n) j) := by
  classical
  have h : perfectPowerTest n ≠ true := fun eq => hpow ((perfectPowerTest_spec n).mp eq)
  rw [aks,if_neg h]

theorem aks_on_power {n : ℕ} (hpow : n.IsPerfectPower) : aks n = false := by
  classical
  rw [aks,if_pos ((perfectPowerTest_spec n).mpr hpow)]

end AKS.IntProgram
