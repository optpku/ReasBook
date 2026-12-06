/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.IsPrimePow
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_1_PrimeCongruence
import Mathlib.Data.Nat.Prime.Basic
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Exercise_3_7_22

/-! The individual branches of the proof of Theorem 21.4, PDF p. 569. -/

public section

namespace AKS

/-- A prime input cannot have a nontrivial perfect-power representation. -/
theorem not_isPerfectPower_of_prime (n : ℕ) (hn : n.Prime) : ¬ Nat.IsPerfectPower n := by
  rintro ⟨_, a, b, _, hb, rfl⟩
  exact Nat.Prime.not_prime_pow hb hn

/-- For a coprime candidate, the order condition is still required. -/
theorem isAdmissible_of_prime_of_coprime (n r : ℕ) (hn : n.Prime) (hr : 1 < r)
    (hcop : Nat.Coprime n r)
    (hord : degreeBound n < orderOf (ZMod.unitOfCoprime n hcop)) :
    IsAdmissible n r :=
  isAdmissible_of_order n r hcop hord

/-- Step-2 selected value at a prime input: if the prime `n` is in the scan range (`2 ≤ n`) and the
step-2 scan finds an admissible `r > 1`, then the selected value `r = aksAdmissibleR n` satisfies
`1 < r ≤ n` and `AKS.IsAdmissible n r`. -/
theorem admissibleR_of_prime (n : ℕ) (hn : n.Prime)
    (h : ∃ r ∈ Finset.Icc 2 n, IsAdmissible n r) :
    aksAdmissibleR n ∈ Finset.Icc 2 n ∧ IsAdmissible n (aksAdmissibleR n) := by
  obtain ⟨hr, hle, hadm, _⟩ := aksAdmissibleR_spec n hn.one_lt
  exact ⟨Finset.mem_Icc.mpr ⟨hr, hle⟩, hadm⟩

/-- Step-4 gcd test at a prime input: for a prime `n` and `1 < r` with `gcd(n, r) > 1`, the
prime `n` divides `r`. -/
theorem dvd_of_prime_of_gcd_gt_one (n r : ℕ) (hn : n.Prime) (hr : 1 < r)
    (hgcd : Nat.gcd n r > 1) : n ∣ r := by
  exact hn.dvd_iff_not_coprime.mpr fun h ↦ (Nat.ne_of_gt hgcd) h

/-- Step-4 gcd branch forces the selected value at a prime input: for a prime `n`, if
`r = aksAdmissibleR n` lies in the scan range `2 ≤ r ≤ n` and satisfies `gcd(n, r) > 1`, then
`r = n`. Hence the step-4 `return false` branch never fires for a prime input. -/
theorem gcd_eq_prime_of_prime (n : ℕ) (hn : n.Prime)
    (hr : aksAdmissibleR n ∈ Finset.Icc 2 n)
    (hgcd : Nat.gcd n (aksAdmissibleR n) > 1) : aksAdmissibleR n = n := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
  have hdvd := dvd_of_prime_of_gcd_gt_one n (aksAdmissibleR n) hn hlo hgcd
  exact le_antisymm hhi (Nat.le_of_dvd (by omega) hdvd)

/-- Step-3 branch of Algorithm AKS at a prime input: if the selected `r = aksAdmissibleR n` equals
`n`, then `aks n = true`. This reuses the step-3 verdict specification `AKS.aks_eq_true_of_eq`
with step-1 branch `AKS.not_isPerfectPower_of_prime`. -/
theorem aks_eq_true_of_prime_of_radmissible (n : ℕ) (hn : n.Prime)
    (hr : aksAdmissibleR n = n) : aks n = true :=
  AKS.aks_eq_true_of_eq n (AKS.not_isPerfectPower_of_prime n hn) hr

/-- Step-4 branch of Algorithm AKS at a prime input: if `n` is prime, the selected
`r = aksAdmissibleR n` differs from `n`, and `gcd(n, r) > 1`, then `aks n = false`. Combined with
`AKS.gcd_eq_prime_of_prime`, this branch is unreachable for a prime input, matching the source's
"the test in step 4 will certainly fail". -/
theorem aks_eq_false_of_prime_of_gcd_gt_one (n : ℕ) (hn : n.Prime)
    (hr : aksAdmissibleR n ≠ n) (hgcd : Nat.gcd n (aksAdmissibleR n) > 1) : aks n = false :=
  AKS.aks_eq_false_of_gcd n (AKS.not_isPerfectPower_of_prime n hn) hr hgcd

end AKS
