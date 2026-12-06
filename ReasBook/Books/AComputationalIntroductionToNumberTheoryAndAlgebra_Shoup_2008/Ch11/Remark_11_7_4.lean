/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Cryptography.DiscreteLog.BabyStepTable

/-!
# Remark 11.7.4

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 358.





See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 358. Lean references include `ReasLib.Cryptography.DiscreteLog.BabyStepTable`.





-/

@[expose] public section

namespace ReasLib.DiscreteLog

/-
Remark 11.7.4: for `m` with `m * m ≥ P.q`, the entries of the baby-step table `T = babyStepTable
P m` are defined exactly at the baby steps `{γ ^ i | i < m}`, so `T β` is `some` iff `β = γ ^ i`
for some `i < m`; missing keys store `⊥` (`none`), and for `m = 0` the table is empty everywhere.
-/
#check (babyStepTable_isSome_iff :
  ∀ (P : DiscreteLogProblem) (m : ℕ), m * m ≥ P.q →
    ∀ β : (ZMod P.p)ˣ, (babyStepTable P m β).isSome ↔ ∃ i : Fin m, P.γ ^ (i : ℕ) = β)

#check (babyStepTable_stored :
  ∀ (P : DiscreteLogProblem) (m : ℕ), m * m ≥ P.q →
    ∀ i : Fin m, babyStepTable P m (P.γ ^ (i : ℕ)) = some i)

#check (babyStepTable_mem :
  ∀ (P : DiscreteLogProblem) (m : ℕ), m * m ≥ P.q →
    ∀ (β : (ZMod P.p)ˣ) (i : Fin m), babyStepTable P m β = some i ↔ P.γ ^ (i : ℕ) = β)

#check (isBabyStepTable_babyStepTable :
  ∀ (P : DiscreteLogProblem) (m : ℕ), m * m ≥ P.q → IsBabyStepTable P m (babyStepTable P m))

end ReasLib.DiscreteLog

end
