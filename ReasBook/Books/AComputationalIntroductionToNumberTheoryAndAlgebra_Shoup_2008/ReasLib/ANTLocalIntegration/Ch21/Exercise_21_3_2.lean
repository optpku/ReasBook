/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Exercise_21_3_2_SophieGermainDensity
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Exercise_21_3_1
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max

/-!
# Exercise 21.3.2: the size of the step-2 value `r`

Shoup, Exercise 21.1 of §21.3: if Conjecture 5.24 is true, then the value `r` discovered in step 2
of Algorithm AKS satisfies `r = O(len(n)^2)`.

The value of step 2 is the concrete selector `AKS.aksAdmissibleR n` and `len(n)` is `Nat.size n`.
Conjecture 5.24 is the item labelled `Conjecture 5.9.1` (the Sophie Germain prime asymptotic
`π⁎(x) ∼ C * x / (log x)^2`), available here as the reusable hypothesis
`AKS.SophieGermainDensity C` (`Ch21.Exercise_21_3_2_SophieGermainDensity`), so the exercise is a
conditional size bound with the conjecture as an explicit hypothesis.

The source's `r = O(len(n)^2)` is stated in mathlib's asymptotic form
`(fun n ↦ (aksAdmissibleR n : ℝ)) =O[atTop] fun n ↦ (Nat.size n : ℝ)^2` on all `n : ℕ`; the source
regime `n ≥ 2` differs only by the finite initial segment.
-/

open Filter Asymptotics
open scoped Asymptotics

namespace AKS

/-- Exercise 21.3.2 (Shoup, Exercise 21.1 of §21.3): assuming Conjecture 5.24 (Conjecture 5.9.1),
the value `r = AKS.aksAdmissibleR n` discovered in step 2 of Algorithm AKS satisfies
`r = O(len(n)^2)`, where `len(n) = Nat.size n`.

The hypothesis `hSG : AKS.SophieGermainDensity C` is the Sophie Germain asymptotic
`π⁎(x) ∼ C * x / (log x)^2`; the estimate holds on the filter `atTop` of all `n : ℕ`, which only
differs from the source regime `n ≥ 2` in a finite initial segment. -/
public theorem aksAdmissibleR_isBigO_of_sophieGermainDensity
    (C : ℝ) (hSG : SophieGermainDensity C) :
    (fun n : ℕ ↦ (aksAdmissibleR n : ℝ)) =O[atTop] fun n : ℕ ↦ (Nat.size n : ℝ) ^ 2 :=
  sorry

/-- Source-prose constant form of Exercise 21.3.2: `r = O(len(n)^2)` holds exactly when the step-2
value is eventually dominated by `K * (len n)^2` for some constant `K ≥ 0`. The constant is not
required to be positive, since `len n ≥ 1` already makes the bounding function unbounded. -/
public theorem aksAdmissibleR_isBigO_iff_eventually_le :
    (fun n : ℕ ↦ (aksAdmissibleR n : ℝ)) =O[atTop] (fun n : ℕ ↦ (Nat.size n : ℝ) ^ 2) ↔
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ᶠ n : ℕ in atTop, (aksAdmissibleR n : ℝ) ≤ K * (Nat.size n : ℝ) ^ 2 :=
  sorry

/-- Admissibility implies the lower bound given by the selected least candidate. -/
public theorem aksAdmissibleR_le_of_isAdmissible {n r : ℕ} (hn : 2 ≤ n)
    (hr : 1 < r) (ha : IsAdmissible n r) :
    aksAdmissibleR n ≤ r :=
  (aksAdmissibleR_spec n hn).2.2.2 r hr ha

/-- Exercise 21.1 with Conjecture 5.24 as the explicit source hypothesis. -/
public theorem aksAdmissibleR_isBigO_of_sophieGermainConjecture
    (h : Nat.sophieGermain_isEquivalent) :
    (fun n : ℕ ↦ (aksAdmissibleR n : ℝ)) =O[atTop] fun n : ℕ ↦ (Nat.size n : ℝ) ^ 2 :=
  aksAdmissibleR_isBigO_of_sophieGermainDensity _
    (sophieGermainDensity_of_isEquivalent h)

end AKS
