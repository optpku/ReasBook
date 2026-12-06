/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_2_1_Input

/-!
# Remark 15.2.1: input to Algorithm SEDL and the `q² ∤ (p - 1)` assumption

Shoup, §15.2 *An algorithm for discrete logarithms*. The input is `p, q, γ, α`, where `p` and `q`
are primes with `q ∣ (p - 1)`, `γ ∈ Z_p^*` generates a subgroup `G` of order `q`, and `α ∈ G`.
The simplifying assumption is `q² ∤ (p - 1)`, equivalently `q ∤ m` with `m := (p - 1) / q`; the
equivalence needs the primeness of `q` and the divisibility `q ∣ p - 1` (because natural division
is truncated without it).

The bundled owner `Ch15.SedlInput p q`, its constructor `Ch15.sedlInput`, and the arithmetic bridge
lemmas `not_dvd_quotient_iff_squareDvdPred` and its directions are owned by the foundation module
`Ch15.Remark_15_2_1_Input`. This file records the labelled source-facing content of the remark: the
source conditions carried by a `SedlInput`, and the arithmetic form of the simplifying assumption.
-/

public section

namespace Ch15

/-- Remark 15.2.1 (1): the modulus `p` is prime. -/
theorem sedlInput_prime_p {p q : ℕ} (S : SedlInput p q) : p.Prime :=
  S.hp

/-- Remark 15.2.1 (2): the order `q` is prime. -/
theorem sedlInput_prime_q {p q : ℕ} (S : SedlInput p q) : q.Prime :=
  S.hq

/-- Remark 15.2.1 (3): `q` divides `p - 1`. -/
theorem sedlInput_dvd {p q : ℕ} (S : SedlInput p q) : q ∣ p - 1 :=
  S.hq_dvd

/-- Remark 15.2.1 (4): the simplifying assumption `q² ∤ (p - 1)` holds. -/
theorem sedlInput_sq_not_dvd {p q : ℕ} (S : SedlInput p q) : ¬ q ^ 2 ∣ p - 1 :=
  S.hsq_not_dvd

/-- Remark 15.2.1 (5): the unit `γ` of `Z_p^*` generates the subgroup `G`, that is
`G = Subgroup.zpowers γ`. -/
theorem sedlInput_generated {p q : ℕ} (S : SedlInput p q) : S.G = Subgroup.zpowers S.γ :=
  S.hG

/-- Remark 15.2.1 (6): the generator `γ` has order `q`. -/
theorem sedlInput_orderOf {p q : ℕ} (S : SedlInput p q) : orderOf S.γ = q :=
  S.horder

/-- Remark 15.2.1 (7): the target `α` lies in the subgroup `G`. -/
theorem sedlInput_mem {p q : ℕ} (S : SedlInput p q) : S.α ∈ S.G :=
  S.hα

/-- Remark 15.2.1 (8): under the source assumptions `q` prime and `q ∣ (p - 1)`, the simplifying
assumption `q² ∤ (p - 1)` is equivalent to `q ∤ m` with `m := (p - 1) / q`. -/
theorem sedlInput_quotient {p q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ p - 1) :
    (¬ q ∣ (p - 1) / q) ↔ ¬ q ^ 2 ∣ p - 1 :=
  not_dvd_quotient_iff_squareDvdPred hq hq_dvd

end Ch15

end
