/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Assumption_21_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_3_1_PowAction

/-!
# Proposition 21.3.4 — the shifted polynomials `g_j` and `g_j(ξ)^n = g_j(ξ^n)`

Shoup, Section 21.2.2, considers the polynomials `g_j := X + j ∈ Z_p[X]` for `j` in the range
`1, …, ℓ`. Under assumption `(A3)`, restated as `σ_n(ξ + j) = (ξ + j)^n`, the elements
`g_j(ξ) = ξ + j ∈ E = Z_p[X] ⧸ (X^r - 1)` satisfy

  `g_j(ξ)^n = g_j(ξ^n)`,

equivalently `σ_n(g_j(ξ)) = g_j(ξ)^n`. The latter is the exponent-locus membership
`n ∈ C(g_j(ξ))` of Definition 21.3.4.
-/

public section

open AKS Polynomial

namespace AKSSetup

/-- The shifted polynomial `g_j = X + j ∈ Z_p[X]` of the AKS correctness stage, for `j : ℕ`
(source range `j = 1, …, ℓ`). -/
noncomputable def g_j (S : AKSSetup) (j : ℕ) : Polynomial (ZMod S.p) :=
  X + C (j : ZMod S.p)

/-- The defining equation of `g_j`: `g_j = X + C j`. This is the source constant `j` embedded in
`Z_p`. -/
@[simp] theorem g_j_def (S : AKSSetup) (j : ℕ) :
    S.g_j j = X + C (j : ZMod S.p) := sorry

/-- Evaluating `g_j = X + j` at `ξ` gives `ξ + j` in `E`: `g_j(ξ) = ξ + j`. -/
theorem g_j_aeval (S : AKSSetup) (j : ℕ) :
    aeval S.quotientXi (S.g_j j) = S.quotientXi + (j : S.QuotientRing) := sorry

/-- Proposition 21.3.4 (1): under assumption `(A3)`, for the polynomials
`g_j = X + j ∈ Z_p[X]` and `j` in the range `1, …, ℓ`, the semilinear action of `σ_n` on `g_j(ξ)` is
the `n`-th power: `σ_n(g_j(ξ)) = g_j(ξ)^n`. -/
theorem sigma_g_j (S : AKSSetup) (hC : S.CongruencesHold) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 S.ell) :
    S.sigma S.n (aeval S.quotientXi (S.g_j j)) = (aeval S.quotientXi (S.g_j j)) ^ S.n := sorry

/-- Proposition 21.3.4 (2): under assumption `(A3)`, for the polynomials
`g_j = X + j ∈ Z_p[X]` and `j` in the range `1, …, ℓ`, one has
`g_j(ξ)^n = g_j(ξ^n)`, where `ξ^n ∈ E` is the second evaluation point. -/
theorem g_j_aeval_pow (S : AKSSetup) (hC : S.CongruencesHold) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 S.ell) :
    (aeval S.quotientXi (S.g_j j)) ^ S.n = aeval (S.quotientXi ^ S.n) (S.g_j j) := sorry

/-- Exponent-locus form of Proposition 21.3.4: under `(A3)` and for `j` in the range
`1, …, ℓ`, the exponent `n` lies in `C(g_j(ξ)) = PowAction.C (fun k ↦ (S.sigma k).toRingHom) S.r`
at `g_j(ξ)`; the coprimality part comes from `S.h_coprime`. -/
theorem exponentLocus_g_j (S : AKSSetup) (hC : S.CongruencesHold) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 S.ell) :
    S.n ∈ PowAction.C (fun k ↦ (S.sigma k).toRingHom) S.r (aeval S.quotientXi (S.g_j j)) := sorry

/-- The evaluation bridge behind Proposition 21.3.4 (2): evaluation of `g : Z_p[X]` at
`ξ^d` is the evaluation at `ξ` of `g` with `X` substituted by `X^d`, so
`g(ξ^d) = g(X^d)(ξ)`. -/
theorem aeval_xi_pow (S : AKSSetup) {d : ℕ} (hd : 1 ≤ d)
    (g : Polynomial (ZMod S.p)) :
    Polynomial.aeval (S.quotientXi ^ d) g =
      Polynomial.aeval S.quotientXi
        (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ d : Polynomial (ZMod S.p)) g) := sorry

/-- In characteristic p the evaluation identity holds for p by Frobenius. -/
theorem aeval_pow (S : AKSSetup) (g : Polynomial (ZMod S.p)) :
    (Polynomial.aeval S.quotientXi g) ^ S.p =
      Polynomial.aeval (S.quotientXi ^ S.p) g := sorry

/-- At exponent n the identity uses (A3) and the actual j range. -/
theorem g_j_pow_aeval_pow (S : AKSSetup) (hC : S.CongruencesHold)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 S.ell) :
    (Polynomial.aeval S.quotientXi (S.g_j j)) ^ S.n =
      Polynomial.aeval (S.quotientXi ^ S.n) (S.g_j j) :=
  g_j_aeval_pow S hC j hj

theorem g_j_aeval_pow_aeval (S : AKSSetup) (hC : S.CongruencesHold)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 S.ell) :
    (Polynomial.aeval S.quotientXi (S.g_j j)) ^ S.n =
      Polynomial.aeval (S.quotientXi ^ S.n) (X + C (j : ZMod S.p)) :=
  g_j_aeval_pow S hC j hj

end AKSSetup

end
