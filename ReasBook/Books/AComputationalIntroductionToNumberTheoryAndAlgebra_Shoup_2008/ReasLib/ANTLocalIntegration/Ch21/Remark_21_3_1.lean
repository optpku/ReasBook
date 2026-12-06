/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Prime.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_1_PrimeBranches
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_1_PrimeCongruence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure

/-!
# Correctness of Algorithm AKS on prime input (Remark 21.3.1)

Shoup §21.2.2 ("Correctness") opens with Theorem 21.4: "If the input to Algorithm AKS is prime, then
the output is true." Its proof: step 1 never fires on a prime; if step 3 does not already return
`true`, then step 4 fails as well (the selected `r = AKS.aksAdmissibleR n` is coprime to the prime
input); and if step 5 is reached, the loop congruences
`(X + j)^n ≡ X^n + j (mod X^r − 1)` hold in `Z_n[X]` by Theorem 21.1 (Fermat's little theorem for
polynomials over `Z_n`, `n` prime), so step 6 returns `true`.

The labeled entry below states this prime-input claim. The branch facts and the step-5 prime
congruence of the source proof are owned by `Ch21.Remark_21_3_1_PrimeBranches` and
`Ch21.Remark_21_3_1_PrimeCongruence` respectively. Shoup Theorem 21.5 is the separate
composite-input statement "composite ⇒ output `false`", owned by its own item, which consumes
this lemma as its completeness direction.
-/

public section

namespace AKS

open Polynomial

/-- Remark 21.3.1: As for the correctness of Algorithm AKS, we first show: if the input `n` to
Algorithm AKS is prime, then the output `AKS.aks n` is `true` (source Theorem 21.4).

Shoup's proof decomposes the claim into: step 1 does not fire (`AKS.not_isPerfectPower_of_prime`),
steps 3 and 4 never reject `n` (`AKS.gcd_eq_prime_of_prime`), and otherwise the step-5 loop
congruences at the selected `r = AKS.aksAdmissibleR n` hold, by the general prime congruence
`AKS.aksCongruence_of_prime`. -/
theorem aks_eq_true_of_natPrime {n : ℕ} (hn : n.Prime) : aks n = true := by
  obtain ⟨hr, hle, _, _⟩ := aksAdmissibleR_spec n hn.one_lt
  refine (aks_eq_true_iff hn.two_le).mpr ⟨not_isPerfectPower_of_prime n hn, ?_⟩
  by_cases heq : aksAdmissibleR n = n
  · exact Or.inl heq
  · have hlt : aksAdmissibleR n < n := lt_of_le_of_ne hle heq
    have hcop := Nat.coprime_of_lt_prime (by omega : aksAdmissibleR n ≠ 0) hlt hn
    exact Or.inr ⟨hcop, fun _ _ ↦ aksCongruence_of_prime hn hr⟩

end AKS
