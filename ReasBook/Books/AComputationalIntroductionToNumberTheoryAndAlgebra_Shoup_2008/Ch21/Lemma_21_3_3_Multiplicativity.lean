/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_3_1_Loci
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Proposition_21_3_3_Composition

/-!
# Multiplicativity of the exponent locus `C(α)` (Lemma 21.3.3)

Shoup, Section 21.2 (the item is labelled *Lemma 21.7* internally). In `E = Z_p[X] / (X^r - 1)`
with `ξ = [X]` and `σ_k` the `Z_p`-algebra endomorphism sending `ξ` to `ξ^k`, the exponent set
`C(α) = {k ∈ Z(r) : σ_k(α) = α^k}` is closed under multiplication: if `k ∈ C(α)` and
`k' ∈ C(α)` then `k k' ∈ C(α)`.

The proof only uses the multiplicativity `σ_{k k'} = σ_k ∘ σ_{k'}` of the endomorphism family and
`α^{k k'} = (α^k)^{k'}`, so the fact is stated over the existing abstract `PowAction` owner
surface: an arbitrary commutative ring `E`, an abstract endomorphism family `σ : ℕ → E →+* E`,
and the explicit hypothesis `PowAction.sigmaMulLaw σ`. The coprimality half `r.Coprime (k * k')`
is `PowAction.Z.mul_mem`; the power-action half `σ (k * k') α = α ^ (k * k')` uses
`PowAction.sigma_mul_sigma` and the homomorphic property of `σ k`. This closure is the primitive
reused by the cardinality bounds Lemma 21.9 / Lemma 21.10 and the contradiction step.
-/

public section

universe u

variable {E : Type u} [CommRing E]

namespace PowAction

/-- Lemma 21.3.3, core closure form over the canonical exponent locus: if the exponents `k` and
`k'` both lie in the exponent locus `C(α) = exponentLocus σ r α` — i.e. both are coprime to `r`
and `σ k α = α ^ k`, `σ k' α = α ^ k'` — and the endomorphism family is multiplicative in its
index (`sigmaMulLaw σ`), then the product `k * k'` again lies in `C(α)`. -/
theorem C_mul_mem (σ : ℕ → E →+* E) (r : ℕ) (α : E) (k k' : ℕ)
    (hk : k ∈ C σ r α) (hk' : k' ∈ C σ r α) (hσ : ∀ a b : ℕ, σ (a * b) = σ a * σ b) :
    k * k' ∈ C σ r α := sorry

/-- Lemma 21.3.3, generic-owner form: the closure statement written directly for the underlying
owner `PowAction.exponentLocus`, so consumers who never mention the source letter `C` can reuse it.
If `k, k' ∈ exponentLocus σ r α` and `sigmaMulLaw σ`, then `k * k' ∈ exponentLocus σ r α`. -/
theorem exponentLocus_mul_mem (σ : ℕ → E →+* E) (r : ℕ) (α : E) (k k' : ℕ)
    (hk : k ∈ exponentLocus σ r α) (hk' : k' ∈ exponentLocus σ r α) (hσ : ∀ a b : ℕ, σ (a * b) = σ a * σ b) :
    k * k' ∈ exponentLocus σ r α := sorry

/-- Lemma 21.3.3, normal-form/spec companion: the membership `k * k' ∈ C σ r α` unwound through
`mem_C_iff`, exposing both closure halves at once — the coprimality `r.Coprime (k * k')` (via
`Z.mul_mem`) and the power-action equality `σ (k * k') α = α ^ (k * k')` (via `sigma_mul_sigma`
and the homomorphic property of `σ k`). -/
theorem mem_C_mul (σ : ℕ → E →+* E) (r : ℕ) (α : E) (k k' : ℕ)
    (hk : k ∈ C σ r α) (hk' : k' ∈ C σ r α) (hσ : ∀ a b : ℕ, σ (a * b) = σ a * σ b) :
    r.Coprime (k * k') ∧ σ (k * k') α = α ^ (k * k') := sorry

/-- Lemma 21.3.3, bridge/iff form: membership of the product `k * k'` in `C σ r α` is equivalent
to the pair of conditions defining the set-builder, `r.Coprime (k * k')` together with
`σ (k * k') α = α ^ (k * k')`. -/
theorem C_mul_mem_iff (σ : ℕ → E →+* E) (r : ℕ) (α : E) (k k' : ℕ) :
    k * k' ∈ C σ r α ↔ 0 < k * k' ∧ r.Coprime (k * k') ∧ σ (k * k') α = α ^ (k * k') := sorry

end PowAction

end
