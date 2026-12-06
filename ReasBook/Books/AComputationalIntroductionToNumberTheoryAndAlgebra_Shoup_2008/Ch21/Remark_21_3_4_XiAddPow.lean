/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Assumption_21_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_1

/-!
# Foundation for Remark 21.3.4: the `ξ + j` identity at an exponent `k ∈ Z(r)`

Shoup, Section 21.2.2, derives the identities `(ξ + j)^n = ξ^n + j` in
`E = Z_p[X] ⧸ (X^r - 1)` (`j = 1, …, ℓ`) from assumption `(A3)`. The only inputs are the
substitution formula for `σ_k` (`AKSSetup.sigma_aeval`) and `ξ^r = 1`; hence the identity holds
for every exponent `k ∈ Z(r)` that satisfies the `(A3)`-shaped family of congruences.

This module records that general form plus the evaluation-naturality bridge
`g(ξ^k) = g(X^k)(ξ)`, both reused by Definition 21.3.4, Proposition 21.3.4, and Lemma 21.3.5.
-/

public section

open AKS Polynomial

namespace AKSSetup

/-- General `(A3)`-shaped hypothesis: the congruences `(ξ + j)^k = ξ^k + j` hold for all
`j = 1, …, ℓ`. -/
def AddPowCongruences (S : AKSSetup) (k : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 S.ell,
    (xi S + (j : S.QuotientRing)) ^ k = xi S ^ k + (j : S.QuotientRing)

/-- Evaluation naturality: substituting `X ↦ X^k` in `g : Z_p[X]` gives
`g(ξ^k) = g(X^k)(ξ)` in `E`. -/
theorem xi_add_pow_eq_aeval_pow (S : AKSSetup) (k : ℕ) (g : Polynomial (ZMod S.p)) :
    aeval (xi S ^ k) g
      = aeval (xi S) (eval₂ (C : ZMod S.p →+* Polynomial (ZMod S.p)) (X ^ k) g) := sorry

end AKSSetup

end
