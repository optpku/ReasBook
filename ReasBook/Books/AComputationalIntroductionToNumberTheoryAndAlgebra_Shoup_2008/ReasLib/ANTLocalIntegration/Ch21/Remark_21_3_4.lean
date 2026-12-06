/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Assumption_21_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Proposition_21_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_4_XiAddPow

/-!
# Remark 21.3.4: identities in `E` implied by assumption `(A3)`

Shoup, Section 21.2.2 ("Correctness"): assumption `(A3)` implies, in the `Z_p`-algebra
`E = Z_p[X] ⧸ (X^r - 1)` with `ξ` the class of `X`, the identities
`(ξ + j)^n = ξ^n + j` for `j = 1, …, ℓ`; for the polynomials `g_j := X + j ∈ Z_p[X]` with `j` in
that range, these identities say `g_j(ξ)^n = g_j(ξ^n)`.

The surrounding prose on `Z(r)`, the maps `σ̂_k = g ↦ g(ξ^k)` and the `σ_k` action is
contextual; those owners live in `Ch21.Definition_21_3_3` / `Ch21.Assumption_21_3_4`.

Clause `(1)` is the source-literal identity in `E`; clause `(2)` is its polynomial-evaluation
form. Both are thin bridges: the general substitution argument lives in `AKSSetup.sigma_aeval`
(`Ch21.Assumption_21_3_4`) and the evaluation-naturality form in
`AKSSetup.xi_add_pow_eq_aeval_pow` (sibling module `Ch21.Remark_21_3_4_XiAddPow`).

The polynomial `g_j = X + j` is owned by `AKSSetup.g_j` in `Ch21.Proposition_21_3_4`; the
sibling module `Ch21.Remark_21_3_4_XiAddPow` provides the general substitution identity and
the evaluation-naturality bridge used by clause `(1)`.
-/

public section

open AKS Polynomial

namespace AKSSetup

/-- Remark 21.3.4 (1): assumption `(A3)` gives, in `E = Z_p[X] ⧸ (X^r - 1)` with `ξ = [X]`, the
identities `(ξ + j)^n = ξ^n + j` for `j = 1, …, ℓ`. The substitution formula for `σ_n`
(`AKSSetup.sigma_aeval`) with `S.n ∈ Z(r)` (from `(A0)`) and `ξ^r = 1` turn the `(A3)`
congruence into this identity. -/
theorem xi_add_pow_of_congruences (S : AKSSetup) (hC : S.CongruencesHold) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 S.ell) :
    (xi S + (j : S.QuotientRing)) ^ S.n = xi S ^ S.n + (j : S.QuotientRing) := sorry

/-- Remark 21.3.4 (2): with the polynomials `g_j := X + j ∈ Z_p[X]`, `j = 1, …, ℓ`, the identities
of (1) say `g_j(ξ)^n = g_j(ξ^n)` in `E`, where `g_j(ξ) = aeval (xi S) (S.g_j j)` and
`g_j(ξ^n) = aeval (xi S ^ S.n) (S.g_j j)`. -/
theorem g_j_aeval_pow_of_congruences (S : AKSSetup) (hC : S.CongruencesHold) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 S.ell) :
    (aeval (xi S) (S.g_j j)) ^ S.n = aeval (xi S ^ S.n) (S.g_j j) := sorry

/-
Remark 21.3.4, context: the restatement of `(A3)` as `σ_n(ξ + j) = (ξ + j)^n` on `j = 1, …, ℓ`
and the general exponent form used by clause (1).
-/
#check @AKSSetup.sigma_acts_pow_on_xi_add
#check @AKSSetup.xi_add_pow_eq_aeval_pow

end AKSSetup

end
