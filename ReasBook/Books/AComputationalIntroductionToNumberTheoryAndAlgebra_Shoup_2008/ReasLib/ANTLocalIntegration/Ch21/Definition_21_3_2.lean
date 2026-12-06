/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup

/-!
# The abstract AKS correctness assumptions (A0)–(A5)

The source assumption display indexed here (the orchestrator-assigned label `Definition 21.3.2`,
which is not a literally printed label in Shoup's text) lists the assumptions used in the
correctness proof of the AKS test: `(A0)` the setup side conditions, `(A1)` `n` is not a prime
power, `(A2)` `p > r`, `(A3)` the congruences `(X + j)^n ≡ X^n + j (mod X^r − 1)` in `Z_p[X]`,
`(A4)` the order of `[n]_r` in `Z_r^*` exceeds `4·len(n)^2`, and `(A5)`
`ℓ > 2·len(n)·⌊r^(1/2)⌋`. The setup `(A0)` is carried by the existing structure `AKSSetup`, and
`(A1)`–`(A5)` are the existing predicates
`AKSSetup.NotPrimePower`, `AKSSetup.PrimeGtR`, `AKSSetup.CongruencesHold`, `AKSSetup.OrderGt` and
`AKSSetup.LengthGt`. This module bundles exactly those clauses.

Because `(A0)` is stored in the structure, `Assumptions S` only has its `(A0)` content when
`S : AKSSetup`; the predicate by itself asserts nothing about arbitrary integers. In the
transcribed display both occurrences of `mod X^r - 1` are garbled by PDF loss of the divisor; the
formalization reads them as congruence modulo `(X^r - 1)`, in line with `(A3)` and Remark 21.3.2.
-/

public section

open AKS

/-- Definition 21.3.2: the abstract assumptions `(A0)`–`(A5)` used to derive the contradiction in
the AKS correctness proof.

`(A0)` `n > 1`, `r > 1`, `ℓ ≥ 1` are integers, `p` is a prime dividing `n`, and `gcd(n, r) = 1`;
this is implicit in the parameter `S : AKSSetup`, whose fields `n`, `r`, `ell`, `p` carry the
side conditions `h_n` (`n > 1`), `h_r` (`r > 1`), `h_ell` (`ℓ ≥ 1`), `h_prime` (`p` prime),
`h_dvd` (`p ∣ n`) and `h_coprime` (`gcd(n, r) = 1`). Thus `Assumptions S` asserts `(A0)` only
because `S` is already an `AKSSetup`; it does not assert anything for arbitrary integers.

`(A1)` `n` is not a prime power, i.e. `S.NotPrimePower`.

`(A2)` `p > r`, i.e. `S.PrimeGtR`.

`(A3)` the congruences `(X + j)^n ≡ X^n + j (mod X^r - 1)` hold in `Z_p[X]` for
`j = 1, …, ℓ`, i.e. `S.CongruencesHold`.

Both occurrences of `mod X^r - 1` in the transcribed display come from PDF loss of the divisor;
both are read here as congruence modulo `(X^r - 1)`, in line with `(A3)` and Remark 21.3.2.

`(A4)` the multiplicative order of `[n]_r ∈ Z_r^*` is greater than `4·len(n)^2`, i.e. `S.OrderGt`.

`(A5)` `ℓ > 2·len(n)·⌊r^(1/2)⌋`, i.e. `S.LengthGt`. -/
def AKSSetup.Assumptions (S : AKSSetup) : Prop :=
  S.NotPrimePower ∧ S.PrimeGtR ∧ S.CongruencesHold ∧ S.OrderGt ∧ S.LengthGt

namespace AKSSetup

/-- The ideal `(X^r - 1)` of `Z_p[X]` for the setup `S`. -/
noncomputable def principalIdeal (S : AKSSetup) : Ideal (Polynomial (ZMod S.p)) :=
  Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p)))

/-- The image of `(X + j)^n` in `Z_p[X] ⧸ (X^r - 1)` for the setup `S`. -/
noncomputable def leftQuotient (S : AKSSetup) (j : ℕ) :
    Polynomial (ZMod S.p) ⧸ S.principalIdeal :=
  Ideal.Quotient.mk S.principalIdeal ((Polynomial.X + Polynomial.C (j : ZMod S.p)) ^ S.n)

/-- The image of `X^n + j` in `Z_p[X] ⧸ (X^r - 1)` for the setup `S`. -/
noncomputable def rightQuotient (S : AKSSetup) (j : ℕ) :
    Polynomial (ZMod S.p) ⧸ S.principalIdeal :=
  Ideal.Quotient.mk S.principalIdeal (Polynomial.X ^ S.n + Polynomial.C (j : ZMod S.p))

/-- Unfolding specification of Definition 21.3.2: `Assumptions` is the conjunction of `(A1)`–`(A5)`
over the standing setup `(A0)`. -/
theorem assumptions_iff (S : AKSSetup) :
    S.Assumptions ↔
      (S.NotPrimePower ∧ S.PrimeGtR ∧ S.CongruencesHold ∧ S.OrderGt ∧ S.LengthGt) :=
  sorry

/-- Source-semantics expansion of Definition 21.3.2: `(A1)`–`(A5)` spelled out as
`¬ IsPrimePow S.n`, `S.r < S.p`, the family of quotient identities `(X + j)^n = X^n + j`
in `Z_p[X] ⧸ (X^r - 1)` for `j ∈ Finset.Icc 1 S.ell`, `4·len(n)^2 < orderOf [n]_r`, and
`2·len(n)·⌊r^(1/2)⌋ < ℓ`. -/
theorem assumptions_spec_expanded (S : AKSSetup) :
    S.Assumptions ↔
      (¬ IsPrimePow S.n ∧ S.r < S.p ∧
        (∀ j ∈ Finset.Icc 1 S.ell, S.leftQuotient j = S.rightQuotient j) ∧
        4 * (Nat.size S.n) ^ 2 < orderOf (ZMod.unitOfCoprime S.n S.h_coprime) ∧
        2 * Nat.size S.n * Nat.sqrt S.r < S.ell) :=
  sorry

/-- Introduction form of Definition 21.3.2: the assumption predicates `(A1)`–`(A5)` together give
`S.Assumptions`. -/
theorem assumptions_of (S : AKSSetup) (h1 : S.NotPrimePower) (h2 : S.PrimeGtR)
    (h3 : S.CongruencesHold) (h4 : S.OrderGt) (h5 : S.LengthGt) : S.Assumptions :=
  sorry

/-- Projection of `(A1)` from the assumptions `(A0)`–`(A5)`. -/
theorem notPrimePower (S : AKSSetup) (h : S.Assumptions) : S.NotPrimePower :=
  sorry

/-- Projection of `(A2)` from the assumptions `(A0)`–`(A5)`. -/
theorem primeGtR (S : AKSSetup) (h : S.Assumptions) : S.PrimeGtR :=
  sorry

/-- Projection of `(A3)` from the assumptions `(A0)`–`(A5)`. -/
theorem congruencesHold (S : AKSSetup) (h : S.Assumptions) : S.CongruencesHold :=
  sorry

/-- Projection of `(A4)` from the assumptions `(A0)`–`(A5)`. -/
theorem orderGt (S : AKSSetup) (h : S.Assumptions) : S.OrderGt :=
  sorry

/-- Projection of `(A5)` from the assumptions `(A0)`–`(A5)`. -/
theorem lengthGt (S : AKSSetup) (h : S.Assumptions) : S.LengthGt :=
  sorry

/-- `leftQuotient` reduces to the image of `(X + j)^n` modulo `X^r - 1`. -/
theorem leftQuotient_def (S : AKSSetup) (j : ℕ) :
    S.leftQuotient j
      = Ideal.Quotient.mk S.principalIdeal ((Polynomial.X + Polynomial.C (j : ZMod S.p)) ^ S.n) :=
  sorry

/-- `rightQuotient` reduces to the image of `X^n + j` modulo `X^r - 1`. -/
theorem rightQuotient_def (S : AKSSetup) (j : ℕ) :
    S.rightQuotient j
      = Ideal.Quotient.mk S.principalIdeal (Polynomial.X ^ S.n + Polynomial.C (j : ZMod S.p)) :=
  sorry

/-- The congruences `(A3)` are exactly the equality of `leftQuotient` and `rightQuotient` for
`j ∈ Finset.Icc 1 S.ell`, matching the canonical owner `AKSSetup.CongruencesHold`. -/
theorem congruencesHold_iff_quotients (S : AKSSetup) :
    S.CongruencesHold ↔ ∀ j ∈ Finset.Icc 1 S.ell, S.leftQuotient j = S.rightQuotient j :=
  sorry

end AKSSetup

end
