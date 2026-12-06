/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_3_1_Loci

/-!
# Notation 21.3.1 — the AKS letter sets `C(α)` and `D(k)`

Shoup, Section 21.2. For a ring element `α` and exponent `k`, with `σ_k` the `Z_p`-algebra
endomorphism of `E = Z_p[X] / (X^r - 1)` sending `ξ = [X]` to `ξ^k`,

`C(α) := {k ∈ Z(r) : σ_k(α) = α^k}`,  `D(k) := {α ∈ E : σ_k(α) = α^k}`,

where `Z(r) = PosZ r` is the set of positive integers coprime to `r`. The letter set `C(α)` is
owned by `PowAction.C` and `D(k)` by `PowAction.D` (the element locus `PowAction.locus (σ k) k`);
`Ch21.Notation_21_3_1_Loci` provides their set-builder specifications and the generic membership
lemmas; the entries below are the source-facing named form of those companion lemmas. This file
records the four memberships `p ∈ C(α)`, `1 ∈ C(α)` (both for all `α ∈ E`), `α ∈ D(p)` (for all
`α ∈ E`) and `1_E ∈ D(k)` (for all `k ∈ Z(r)`).
-/

public section

universe u

variable {E : Type u} [CommRing E]

/-- Notation 21.3.1 (1): `p ∈ C(α)` for all `α ∈ E`. The source's preceding discussion supplies
that `σ_p` acts like the `p`-power map on every `α ∈ E`; `p ∈ Z(r)` is the hypotheses `p` prime and
`r.Coprime p`. -/
theorem PowAction.C_mem_of_prime (σ : ℕ → E →+* E) (r p : ℕ) (hp : p.Prime)
    (hrp : r.Coprime p) (h : ∀ α : E, σ p α = α ^ p) : ∀ α : E, p ∈ PowAction.C σ r α :=
  sorry

/-- Notation 21.3.1 (2): `1 ∈ C(α)` for all `α ∈ E`, since `σ_1` acts like the identity map
`α ↦ α^1` at every `α`, and `1 ∈ Z(r)` because `gcd(r, 1) = 1`. -/
theorem PowAction.C_one_mem (σ : ℕ → E →+* E) (r : ℕ) (h : ∀ α : E, σ 1 α = α) :
    ∀ α : E, 1 ∈ PowAction.C σ r α :=
  sorry

/-- Notation 21.3.1 (3): `α ∈ D(p)` for all `α ∈ E`, i.e. `σ_p` acts like the `p`-power map on
`α`; `p ∈ Z(r)` is the hypotheses `p` prime and `r.Coprime p`. -/
theorem PowAction.D_mem_of_prime (σ : ℕ → E →+* E) (r p : ℕ) (hp : p.Prime)
    (hrp : r.Coprime p) (h : ∀ α : E, σ p α = α ^ p) : ∀ α : E, α ∈ PowAction.D σ p :=
  sorry

/-- Notation 21.3.1 (4): `1_E ∈ D(k)` for all `k ∈ Z(r)`, since `σ_k(1) = 1 = 1^k` as `σ_k` is a
ring homomorphism; the hypothesis `hone` records that every `σ k` fixes the unit (automatic for
ring endomorphisms), and the source domain `k ∈ Z(r)` is the hypothesis `k ∈ PowAction.PosZ r`. -/
theorem PowAction.D_one_mem (σ : ℕ → E →+* E) (r : ℕ) (hone : ∀ k : ℕ, σ k 1 = 1) :
    ∀ k : ℕ, k ∈ PosZ r → (1 : E) ∈ PowAction.D σ k :=
  sorry

end
