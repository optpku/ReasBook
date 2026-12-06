/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_4_Subgroup
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Remark 11.6.4 (§11.3): working in the prime-order subgroup of Z_p^*

In the Diffie–Hellman presentation of §11.3 one works with a generator `γ` of a subgroup
`G = Subgroup.zpowers γ` of `Z_p^*` of prime order `q`, rather than with a generator of all of
`Z_p^*`. The source gives several (informal) motivations: there are no known discrete-logarithm
algorithms that are any more practical in `G` than in `Z_p^*`, provided the order `q` of `G` is
sufficiently large; working in `G` makes the protocol substantially more efficient; typical
implementations take `p` of 1024 bits (protecting against subexponential-time algorithms, §15.2)
and `q` of 160 bits (protecting against square-root-time algorithms, §11.2.2 and §11.2.5); and
modular exponentiation runs several times faster with "short" 160-bit exponents than with "long"
1024-bit exponents.

Here `Z_p^*` is the unit group `(ZMod p)ˣ`, `G` is the canonical generated subgroup
`Subgroup.zpowers γ`, and the prime order is the hypothesis `Nat.card (Subgroup.zpowers γ) = q`
with `[Fact q.Prime]`. The subgroup data, the exponent reduction and the companion API are owned
by `Ch11.Remark_11_6_4_Subgroup`. The performance and security claims are not formalized; the
formalizable content is the subgroup order, the properness of `G` in `Z_p^*`, and the
modular reduction of protocol exponents modulo `q`. The labeled clauses are atomic: (1) the
generated subgroup's cardinality is the base's order `orderOf γ = q`; (2) `⟨γ⟩` is a proper
subgroup of `Z_p^*` when `q < Nat.card (ZMod p)ˣ`; (3) and (4) exponent reduction
`γ ^ (m % q) = γ ^ m` for a raw base `γ`, and its transport to the bundled `PrimeOrderBase`.

Statements only; every theorem body is `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Remark 11.6.4 (1): a base `γ` whose generated subgroup `G = Subgroup.zpowers γ` of `Z_p^*`
has prime order `q` has order `q` itself: `orderOf γ = q`. Thus `γ` generates the prime-order
subgroup `G`, and no generator of all of `Z_p^*` is required in the protocol presentation. -/
theorem primeOrderSubgroup_orderOf {p q : ℕ} [Fact q.Prime] (γ : (ZMod p)ˣ)
    (hcard : Nat.card (Subgroup.zpowers γ) = q) : orderOf γ = q :=
  sorry

/-- Remark 11.6.4 (2): if moreover `q` is strictly smaller than the cardinality of `Z_p^*`, the
prime-order subgroup `G = Subgroup.zpowers γ` is a proper subgroup of `Z_p^*`, so `γ` is not a
generator of `Z_p^*` in that case. -/
theorem primeOrderSubgroup_proper {p q : ℕ} [Fact q.Prime] (γ : (ZMod p)ˣ)
    (hcard : Nat.card (Subgroup.zpowers γ) = q) (hproper : q < Nat.card (ZMod p)ˣ) :
    Subgroup.zpowers γ ≠ ⊤ :=
  sorry

/-- Remark 11.6.4 (3): inside the prime-order subgroup `G = ⟨γ⟩` of order `q > 0`, a protocol
exponent `m` may be reduced modulo `q` without changing the group element,
`γ ^ (m % q) = γ ^ m`. This is the formal content of using "short" exponents in `G`; no speed
comparison between exponent lengths is claimed. -/
theorem primeOrderSubgroup_pow_mod {p q : ℕ} (γ : (ZMod p)ˣ)
    (hcard : Nat.card (Subgroup.zpowers γ) = q) (hq : 0 < q) (m : ℕ) :
    γ ^ (m % q) = γ ^ m :=
  sorry

/-- Remark 11.6.4 (4): the same exponent reduction transported to the bundled base data
`PrimeOrderBase p q` of §11.3: if its stored generator generates a subgroup of order `q > 0`, then
`B.generatedBy ^ (m % q) = B.generatedBy ^ m`. -/
theorem primeOrderBase_pow_mod {p q : ℕ} (B : PrimeOrderBase p q)
    (hcard : Nat.card (Subgroup.zpowers B.generatedBy) = q) (hq : 0 < q) (m : ℕ) :
    B.generatedBy ^ (m % q) = B.generatedBy ^ m :=
  sorry

end DiscreteLog
