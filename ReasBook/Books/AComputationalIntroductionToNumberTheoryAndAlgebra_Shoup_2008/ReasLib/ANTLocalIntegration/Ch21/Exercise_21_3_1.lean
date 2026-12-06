/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2_AksCongruence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_Composite
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure

/-! Correctness branch after selection of the least admissible r,
PDF p. 570. A composite input reaches the congruence tests only when
gcd(n,r)=1, in which case every prime divisor of n exceeds r. -/

public section

open AKS

namespace AKS

/-- The branch reaching the step-5 congruence tests. -/
def CandidateBranch (n r : ℕ) : Prop :=
  ¬ Nat.IsPerfectPower n ∧ r = aksAdmissibleR n ∧ r ≠ n ∧ Nat.gcd n r = 1

/-- Unfolding specification of `AKS.CandidateBranch`. -/
theorem candidateBranch_iff (n r : ℕ) :
    CandidateBranch n r ↔
      ¬ Nat.IsPerfectPower n ∧ r = aksAdmissibleR n ∧ r ≠ n ∧ Nat.gcd n r = 1 :=
  sorry

/-- Step 3 fails on the candidate branch: `r ≠ n`, so the procedure does not return `true` in
step 3. -/
theorem candidateBranch_step3 {n r : ℕ} (h : CandidateBranch n r) : r ≠ n :=
  sorry

/-- The test for gcd greater than one does not fire on this branch. -/
theorem candidateBranch_step4 {n r : ℕ} (h : CandidateBranch n r) : Nat.gcd n r = 1 :=
  sorry

/-- On the candidate branch `r` is the value selected in step 2, `r = aksAdmissibleR n`, so the
step-5 loop bound is `aksLoopBound n r`. -/
theorem candidateBranch_r_eq {n r : ℕ} (h : CandidateBranch n r) : r = aksAdmissibleR n :=
  sorry

/-- If `r = aksAdmissibleR n`, the step-5 loop bound `aksLoopBound n r` is the bound
`aksLoopBound n (aksAdmissibleR n)` appearing in `AKS.aks_eq_true_iff`. -/
theorem aksLoopBound_eq_of_r_eq {n r : ℕ} (hr : r = aksAdmissibleR n) :
    aksLoopBound n r = aksLoopBound n (aksAdmissibleR n) :=
  sorry

/-- The source's "all prime factors of `n` are greater than `r`": every prime divisor of `n`
exceeds `r`. -/
def AllPrimeFactorsGt (n r : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → r < p

/-- Unfolding specification of `AKS.AllPrimeFactorsGt`. -/
theorem allPrimeFactorsGt_iff (n r : ℕ) :
    AllPrimeFactorsGt n r ↔ ∀ p, p.Prime → p ∣ n → r < p :=
  sorry

/-- The selected value `r = aksAdmissibleR n` satisfies `1 < r`; this is the source's side
condition `r > 1` from step 2 for an input `n ≥ 2`. -/
theorem aksAdmissibleR_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < aksAdmissibleR n :=
  sorry

/-- On the candidate branch for `n` with `2 ≤ n`, the selected value `r` satisfies `1 < r`. -/
theorem candidateBranch_r_pos {n r : ℕ} (hn : 2 ≤ n) (h : CandidateBranch n r) : 1 < r :=
  sorry

/-- Minimality of r rules out any prime divisor of n at or below r. -/
theorem allPrimeFactorsGt_of_gcd_eq_one {n r : ℕ} (hn : 2 ≤ n)
    (hr : r = aksAdmissibleR n) (hgcd : Nat.gcd n r = 1) :
    AllPrimeFactorsGt n r :=
  sorry

/-- The source's step-5 congruence family `(21.2)` for input `n` and step-2 value `r`: for
every `j = 1, …, aksLoopBound n r` the test `aksCongruence n r j` holds in
`ZMod n[X] ⧸ (X^r − 1)`. -/
def StepFiveCongruences (n r : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 (aksLoopBound n r), aksCongruence n r j

/-- Unfolding specification of `AKS.StepFiveCongruences`. -/
theorem stepFiveCongruences_iff (n r : ℕ) :
    StepFiveCongruences n r ↔
      ∀ j ∈ Finset.Icc 1 (aksLoopBound n r), aksCongruence n r j :=
  sorry

/-- The step-5 loop bound `aksLoopBound n r = 2·len(n)·⌊r^(1/2)⌋ + 1` is positive. -/
theorem aksLoopBound_pos (n r : ℕ) : 0 < aksLoopBound n r :=
  sorry

/-- If all step-5 tests pass in `ZMod n[X] ⧸ (X^r − 1)`, then, for a prime divisor `p` of `n`,
the same congruences hold in `ZMod p[X] ⧸ (X^r − 1)`, i.e. `AKSSetup.CongruencesHold` for the
setup `(A0)` built from `n, r, aksLoopBound n r, p`. This is the source's reduction
`Z_n [X] → Z_p [X]` via `aksCongruence_cast`. -/
theorem congruencesHold_of_stepFiveCongruences {n r p : ℕ} (hp : p.Prime) (hpdvd : p ∣ n)
    (hcop : Nat.Coprime n r) (hn : 1 < n) (hr : 1 < r) :
    StepFiveCongruences n r →
      (AKSSetup.of n r (aksLoopBound n r) p hp hpdvd hcop hn hr
        (Nat.succ_le_of_lt (aksLoopBound_pos n r))).CongruencesHold :=
  sorry

/-- A composite input cannot take the r = n accepting branch, and the
coprime continuation has all prime factors greater than r. -/
theorem exercise_21_3_1 {n r : ℕ} (hn : isComposite n) (hpow : ¬ Nat.IsPerfectPower n)
    (hr : r = aksAdmissibleR n) :
    r ≠ n ∧ (Nat.gcd n r = 1 → AllPrimeFactorsGt n r) :=
  sorry

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 570. Lean references include `AKS.exercise_21_3_1`, `AKSSetup.CongruencesHold`.







 -/
theorem stepFiveCongruences_congruencesHold {n r p : ℕ} (hs : StepFiveCongruences n r)
    (hp : p.Prime) (hpdvd : p ∣ n) (hcop : Nat.Coprime n r) (hn : 1 < n) (hr : 1 < r) :
    (AKSSetup.of n r (aksLoopBound n r) p hp hpdvd hcop hn hr
      (Nat.succ_le_of_lt (aksLoopBound_pos n r))).CongruencesHold :=
  sorry

/-- Step-5 branch read-off for the Exercise 21.3.1 contradiction argument, on the step-3-failing
branch: for `2 ≤ n` with `r = aksAdmissibleR n ≠ n` and `gcd(n, r) = 1`, if Algorithm AKS accepts
`n`, then `n` is not a prime power and all step-5 tests pass
(`AKS.StepFiveCongruences n r`). This is the step-5 direction obtained from
`AKS.aks_eq_true_iff`; it states the accepted branch, not a converse. -/
theorem stepFiveCongruences_of_aks_eq_true {n r : ℕ} (hn : 2 ≤ n) (hr : r = aksAdmissibleR n)
    (hne : r ≠ n) (hgcd : Nat.gcd n r = 1) (h : aks n = true) : StepFiveCongruences n r :=
  sorry

end AKS

end
