/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Assumption_21_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_7_PowAction

/-!
# Remark 21.3.6: the forced σ_p power action versus assumption (A3)

Shoup, Section 21.2: because the `p`-power map on `E = Z_p[X] ⧸ (X^r - 1)` is a `Z_p`-algebra
endomorphism and `ξ^p = σ_p ξ`, the map `σ_p` acts like the `p`-power map on all of `E`. By
contrast there is no reason why `σ_n` should act like the `n`-power map on any particular element
of `E`, so assumption (A3), which asserts `σ_n(ξ + j) = (ξ + j)^n` for `j = 1, …, ℓ`, is
suspicious and is what the subsequent argument exploits.

The first statement below records the forced global `p`-power action; the second records the
suspicious `(A3)` hypothesis on the elements `ξ + j`. The generic locus `PowAction.locus` is the
unrestricted set `{α | σ α = α ^ k}`; the source letter set
`D(k) = {α : E | σ_k(α) = α^k}` is `PowAction.D`, which agrees with `PowAction.locus (σ k) k`;
the source's exponent restriction `k ∈ Z(r)` is a hypothesis at use sites.
-/

public section

open AKS AKSSetup

/-- Remark 21.3.6: on all of `E`, the map `σ_p` acts like the `p`-power map. This is the forced
global behavior recalled in the source before the notation `C(α)` and `D(k)` is introduced. -/
theorem AKSSetup.sigma_p_power_map (S : AKSSetup) (α : S.QuotientRing) :
    S.sigma S.p α = α ^ S.p := sorry

/-- Remark 21.3.6: assumption `(A3)` in its `n`-power-action form, namely that `σ_n` acts like
the `n`-power map on the particular elements `ξ + j`, `j = 1, …, ℓ`. The source stresses that no
reason forces this behavior on individual elements, so this is recorded only as the hypothesis. -/
theorem AKSSetup.sigma_n_power_on_xi_add (S : AKSSetup) (hC : S.CongruencesHold) :
    ∀ j ∈ Finset.Icc 1 S.ell,
      S.sigma S.n (S.quotientXi + (j : S.QuotientRing))
        = (S.quotientXi + (j : S.QuotientRing)) ^ S.n := sorry

/-- Assumption `(A3)` places each element `ξ + j`, `j = 1, …, ℓ`, in the `n`-power-action locus
`PowAction.locus (S.sigma S.n) S.n`; this is the `D(n)`-style reading of `(A3)` used by the
subsequent notation. -/
theorem AKSSetup.sigma_n_power_on_xi_add_mem_locus (S : AKSSetup) (hC : S.CongruencesHold)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 S.ell) :
    S.quotientXi + (j : S.QuotientRing) ∈ PowAction.locus (S.sigma S.n).toRingHom S.n := sorry

end

/- Provenance for Remark 21.3.6: the generic locus and the letter sets `C(α)`/`D(k)` of the
notation introduced right after this remark are owned by the following declarations. -/
#check PowAction.mem_locus
#check PowAction.mem_D_iff
#check PowAction.D_eq_locus
#check PowAction.C
#check PowAction.D
