/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_3_1_PowAction

/-!
# Membership facts for the AKS letter sets `C(α)` and `D(k)` (Notation 21.3.1)

Shoup, Section 21.2, writes `E = Z_p[X] / (X^r - 1)` and, for `α ∈ E` and `k ∈ Z(r)`, the two
letter sets

  `C(α) := {k ∈ Z(r) : σ_k(α) = α^k}`,  `D(k) := {α ∈ E : σ_k(α) = α^k}`,

with `Z(r) = PowAction.PosZ r` the set of *positive* integers coprime to `r`. The owners
`PowAction.C` and `PowAction.D` (the generic element locus `PowAction.locus (σ k) k`) live in
`Ch21.Notation_21_3_1_PowAction`; this module records the four membership facts of the notation,
in generic form over an abstract family `σ : ℕ → E →+* E` of ring endomorphisms.

The source restricts the exponent `k` of `D(k)` to `k ∈ Z(r)`; that restriction is an explicit
hypothesis at the use sites below, never a condition on the elements of `D(k)`.
-/

public section

universe u

variable {E : Type u} [CommRing E]

namespace PowAction

/-- Generic form of `p ∈ C(α)`: whenever `p` is prime, `p` is coprime to `r` (so `p ∈ Z(r)`), and
`σ p` acts like the `p`-power map on every element, the exponent `p` lies in `C(α)` for every
`α ∈ E`. -/
theorem mem_C_prime_spec (σ : ℕ → E →+* E) (r p : ℕ) (hp : p.Prime)
    (hrp : r.Coprime p) (h : ∀ α : E, σ p α = α ^ p) : ∀ α : E, p ∈ C σ r α := sorry

/-- Generic form of `1 ∈ C(α)`: `1 ∈ Z(r)` because `gcd(r, 1) = 1`, and `1 ∈ C σ r α` for every
`α` once `σ 1` acts like the identity map. -/
theorem mem_C_one_spec (σ : ℕ → E →+* E) (r : ℕ) (h : ∀ α : E, σ 1 α = α) :
    ∀ α : E, 1 ∈ C σ r α := sorry

/-- Generic form of `α ∈ D(p)`: whenever `p` is prime, `p ∈ Z(r)` and `σ p` acts like the
`p`-power map on every element, each `α` lies in `D(p)`. -/
theorem mem_D_prime_spec (σ : ℕ → E →+* E) (r p : ℕ) (hp : p.Prime) (hrp : r.Coprime p)
    (h : ∀ α : E, σ p α = α ^ p) : ∀ α : E, α ∈ D σ p := sorry

/-- Generic form of `1_E ∈ D(k)`: for every `k ∈ Z(r)`, the unit `1` lies in `D(k)`, since
`σ k` is a ring homomorphism and hence `σ k 1 = 1 = 1 ^ k`. -/
theorem mem_D_one_spec (σ : ℕ → E →+* E) (r : ℕ) :
    ∀ k : ℕ, k ∈ PosZ r → (1 : E) ∈ D σ k := sorry

end PowAction

end
