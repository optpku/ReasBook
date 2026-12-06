/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_3_Exponents
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_3_Evaluation

/-!
# Definition 21.3.3: the exponent set `Z^(r)` and the evaluation maps `σ̂_k`

Shoup, Section 21.2.2, fixes the AKS setup `S` and `E = Z_p[X] ⧸ (X^r - 1)` with `ξ = [X]`.
Definition 21.3.3 introduces

* the set `Z^(r)` of all positive integers `k` with `gcd(r, k) = 1`, its multiplicativity, and the
  memberships `n, p ∈ Z^(r)` under `(A0)`;
* for `k ∈ Z^(r)` the `Z_p`-algebra homomorphism `σ̂_k : Z_p[X] → E`, `g ↦ g(ξ^k)`.

The reusable owners live in the sibling modules: `PowAction.PosZ` for `Z^(r)` (positive part of
`PowAction.Z r`) and `AKSSetup.quotientEvaluation` for `σ̂_k = Polynomial.aeval (xi S ^ k)`.
-/

public section

open Polynomial

noncomputable section

/-- Definition 21.3.3: `Z^(r)`, the set of positive integers `k` with `gcd(r, k) = 1`. -/
abbrev PosZ := PowAction.PosZ

/-- Definition 21.3.3, source form: for `k ∈ Z^(r)`, the map `σ̂_k : Z_p[X] → E` is the
`Z_p`-algebra homomorphism sending `g ∈ Z_p[X]` to `g(ξ^k)`. -/
abbrev quotientEvaluation := AKSSetup.quotientEvaluation

end

end
