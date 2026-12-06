/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_2_1_PolynomialBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure

/-!
# Definition 21.2.1 (Shoup §21.2.1, "Running time analysis")

Shoup, Section 21.2.1:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 567.





The passage states two independent mathematical clauses, formalized as the two labeled entries below:

1. **Running-time reduction.** If step 2 of Algorithm AKS returns a value `r` that is bounded by a
   polynomial in `len(n)`, and the remaining computations — the perfect-power test of step 1 and
   the mod-`X^r − 1` arithmetic of step 5 — cost `(r + len(n))^{O(1)}`, then the total number of
   operations is bounded by a polynomial in `len(n)`. The reusable owner of "bounded by a
   polynomial in `len(n)`" is `AKS.IsPolynomialInLen` in the directly importable foundation module
   `Ch21.Definition_21_2_1_PolynomialBound`; the step-2 candidate value is the source-facing
   selector `AKS.aksAdmissibleR` of `Ch21.Theorem_21_3_4_AksProcedure`, and `len(·)` is the
   repository convention `len a = Nat.size a`.
2. **Correctness criterion.** The procedure `AKS.aks n` outputs `true` if and only if `n` is prime.

The two clauses concern distinct objects (a cost estimate versus the algorithm's verdict) and are
therefore kept atomic rather than combined into a single conjunction.
-/

public section

open Filter Asymptotics

namespace AKS

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 567.








The two hypotheses are the source's two ingredients: the step-2 output being polynomially bounded
in `len(n)`, and all other computations running in time `(r + len(n))^{O(1)}`. The conclusion is
the passage's "Algorithm AKS runs in polynomial time", stated for an explicit operation count so
that no cost model is assumed. The `=O[atTop]` form follows the chapter's running-time convention
`Asymptotics.IsBigO` at `Filter.atTop` (`Ch20/Remark_20_6_7.lean`), so that later items may combine
it with the concrete bound `r = O(len(n)^5)` of Theorem 21.2; the unfolding companion
`AKS.isPolynomialInLen_iff` exposes the equivalent explicit-constant form. -/
theorem aksRunCost_isBigO_of_polynomial_admissibleR (ops : ℕ → ℕ) (c : ℕ)
    (hr : IsPolynomialInLen aksAdmissibleR)
    (hops : (fun n : ℕ ↦ (ops n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ ((aksAdmissibleR n : ℝ) + (Nat.size n : ℝ)) ^ c) :
    IsPolynomialInLen ops :=
  sorry

/-- Definition 21.2.1 (2) (source: "Correctness means that it outputs true if and only if `n` is
prime"): the correctness criterion of Algorithm AKS. For every input `n > 1`, the procedure
`AKS.aks n` of Fig. 21.1 returns `true` if and only if `n` is prime.

This is the source-facing "if and only if" reading of correctness, stated at the source's `n > 1`
regime (equivalently `2 ≤ n`, the regime of `AKS.aks_eq_true_iff`). Its two directions are the
existing owners `AKS.aks_eq_true_imp_prime` (soundness, `Ch21/Theorem_21_3_4.lean`) and
`AKS.aks_eq_true_of_natPrime` (completeness, `Ch21/Remark_21_3_1.lean`). -/
theorem aks_eq_true_iff_prime {n : ℕ} (hn : 1 < n) : aks n = true ↔ n.Prime :=
  sorry

end AKS

public section

-- Canonical owners and reusable anchors used above, for downstream reference.
#check @AKS.IsPolynomialInLen
#check @AKS.isPolynomialInLen_iff
#check @AKS.isPolynomialInLen_of_le
#check @AKS.isPolynomialInLen_add_size_pow
#check @AKS.aksAdmissibleR
#check @AKS.IsAdmissible
#check @AKS.aks
#check @Asymptotics.IsBigO
#check @Nat.size
#check @Nat.Prime

end
