/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_1

/-!
# Theorem 21.3.3 (source Theorem 21.4)

Shoup Theorem 21.4: if the input to Algorithm AKS is prime, then the output is `true`.

The concrete procedure is `AKS.aks : ℕ → Bool`, and the prime-input correctness statement is
already owned by `AKS.aks_eq_true_of_natPrime` in `Ch21.Remark_21_3_1`. This item is a canonical
reuse: primality `n.Prime` on `ℕ` directly expresses the source input condition.
-/

public section

open AKS

/-
Theorem 21.3.3 (source Theorem 21.4): if the input `n` to Algorithm AKS is prime, then the
output `aks n` is `true`.
-/
#check AKS.aks
#check AKS.aks_eq_true_of_natPrime

end
