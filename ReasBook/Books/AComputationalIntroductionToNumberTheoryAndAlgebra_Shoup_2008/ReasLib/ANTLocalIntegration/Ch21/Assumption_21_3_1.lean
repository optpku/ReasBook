/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup

/-!
# Assumption 21.3.1: the AKS correctness-stage assumptions

Shoup, Chapter 21, "21.2.2 Correctness", records the abstract assumptions of the AKS
primality test. The standing context `(A0)` is owned by the data-carrying structure
`AKS.AKSSetup`. Clauses (1)--(6) of `(A0)` project the standing fields of that structure; clauses
(7) and (8), the conditions `(A1)` (not a prime power) and `(A2)` (`p > r`), are assumptions about
`S` stated through the existing predicates `AKSSetup.NotPrimePower` and `AKSSetup.PrimeGtR`.
-/

public section

open AKS

namespace AKSSetup

/-- Assumption 21.3.1 (6): `gcd(n, r) = 1`, equivalently `Nat.Coprime S.n S.r` via
`Nat.coprime_iff_gcd_eq_one`. -/
theorem gcdN (S : AKSSetup) : S.n.gcd S.r = 1 :=
  sorry

/-- Assumption 21.3.1 (1): `n > 1`. -/
theorem posN (S : AKSSetup) : 1 < S.n := S.h_n

/-- Assumption 21.3.1 (2): `r > 1`. -/
theorem posR (S : AKSSetup) : 1 < S.r := S.h_r

/-- Assumption 21.3.1 (3): `ℓ ≥ 1`. -/
theorem ellPos (S : AKSSetup) : 1 ≤ S.ell := S.h_ell

/-- Assumption 21.3.1 (4): the integer `p` is prime. -/
theorem primeP (S : AKSSetup) : Nat.Prime S.p := S.h_prime

/-- Assumption 21.3.1 (5): the prime `p` divides `n`. -/
theorem dvdP (S : AKSSetup) : S.p ∣ S.n := S.h_dvd

/-- Assumptions (A1) and (A2) are premises over the standing setup (A0). -/
def FirstTwoAssumptions (S : AKSSetup) : Prop := S.NotPrimePower ∧ S.PrimeGtR

theorem firstTwoAssumptions_spec (S : AKSSetup) (h : S.FirstTwoAssumptions) :
    S.NotPrimePower ∧ S.r < S.p := by sorry

end AKSSetup

end
