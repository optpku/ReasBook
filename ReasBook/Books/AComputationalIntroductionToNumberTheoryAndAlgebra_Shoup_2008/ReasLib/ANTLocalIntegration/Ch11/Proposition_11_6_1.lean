/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Proposition_11_6_1_SharedKey
public import Mathlib.Data.ZMod.Units

/-!
# Proposition 11.6.1 (§11.3): agreement of Alice's and Bob's Diffie–Hellman keys

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 353.





`κA = β ^ x = (γ ^ y) ^ x = γ ^ (x * y) = (γ ^ x) ^ y = α ^ y = κB`,

and hence Alice and Bob share the same secret key `κ := κA = κB`.

Formalization map. The reusable primitive datum (source's tuple `(γ, x, α, y, β, κ)` plus its
one-sided computation and agreement lemmas) is owned by the sibling foundation module
`Ch11.Proposition_11_6_1_SharedKey` as `DiscreteLog.DiffieHellmanSharedKey`, whose fields name
`α = γ ^ x`, `β = γ ^ y` and `κ = γ ^ (x * y)`. The labeled source-facing entries state the
proposition's chain over an arbitrary shared-key presentation `S : DiffieHellmanSharedKey G` in a
`CommGroup`, subdivided into its independent clauses (`(1)` Alice's side `κA = β ^ x = κ`,
`(2)` Bob's side `κB = α ^ y = κ`, and the conclusion `(3)` `κA = κB`), followed by `(4)` the
specialization to the §11.3 telephone-book setting over `Z_p^* = (ZMod p)ˣ`. The naked-exponent
agreement lemma `DiscreteLog.diffieHellman_sharedKey_agree` lives in the foundation module.

Statements only; every theorem body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Proposition 11.6.1 (1) (§11.3, Alice's side of the source's chain): Alice's computed key
`κA = β ^ x` equals the shared value `κ = γ ^ (x * y)`, i.e.
`κA = β ^ x = (γ ^ y) ^ x = γ ^ (x * y)`. Here `α = γ ^ x` and `β = γ ^ y` are the public keys
recorded in `S`, so this is the segment of the source's chain that Alice can evaluate, since she
holds Bob's public key `β` and her own secret `x`. -/
theorem proposition_11_6_1_aliceKey {G : Type u} [CommGroup G] (S : DiffieHellmanSharedKey G) :
    S.bobPublicKey ^ S.aliceSecret = S.sharedValue :=
  sorry

/-- Proposition 11.6.1 (2) (§11.3, Bob's side of the source's chain): Bob's computed key
`κB = α ^ y` equals the shared value `κ = γ ^ (x * y)`, i.e.
`γ ^ (x * y) = (γ ^ x) ^ y = α ^ y = κB`. This is the segment of the source's chain that Bob can
evaluate, since he holds Alice's public key `α` and his own secret `y`. -/
theorem proposition_11_6_1_bobKey {G : Type u} [CommGroup G] (S : DiffieHellmanSharedKey G) :
    S.alicePublicKey ^ S.bobSecret = S.sharedValue :=
  sorry

/-- Proposition 11.6.1 (3) (§11.3, the source's conclusion `κA = κB`): Alice's key `κA = β ^ x` and
Bob's key `κB = α ^ y` coincide, with common value `κ = γ ^ (x * y)`; hence Alice and Bob share
the same secret key `κ := κA = κB`. -/
theorem proposition_11_6_1_sharedSecretAgreement {G : Type u} [CommGroup G]
    (S : DiffieHellmanSharedKey G) :
    S.bobPublicKey ^ S.aliceSecret = S.alicePublicKey ^ S.bobSecret :=
  sorry

/-- Proposition 11.6.1 (4) (§11.3 telephone-book specialization): for a generator `γ` of a prime
order `q` subgroup of `Z_p^* = (ZMod p)ˣ`, with `q ∣ p - 1` and secret exponents `x`, `y` in
`{0, …, q - 1}`, the keys `κA = β ^ x` and `κB = α ^ y` computed from
`α = γ ^ x`, `β = γ ^ y` coincide. -/
theorem proposition_11_6_1_telephoneBookAgreement (p q : ℕ) (hp : Fact p.Prime) (hq : q.Prime)
    (hqp : q ∣ p - 1) (γ : (ZMod p)ˣ) (hγ : orderOf γ = q) (x y : ℕ) (hx : x < q) (hy : y < q) :
    (DiffieHellmanSharedKey.ofSecrets γ x y).bobPublicKey ^ x =
      (DiffieHellmanSharedKey.ofSecrets γ x y).alicePublicKey ^ y :=
  sorry

/- Source object anchors for Proposition 11.6.1: the shared-key owner and its computation/agreement
companions, the §11.3 parameter and key owners it builds on, and the concrete `Z_p^*` anchors. -/
#check @DiffieHellmanSharedKey
#check @DiffieHellmanSharedKey.ofSecrets
#check @DiffieHellmanSharedKey.aliceKey
#check @DiffieHellmanSharedKey.bobKey
#check @DiffieHellmanSharedKey.aliceKey_eq_bobKey
#check @proposition_11_6_1_aliceKey
#check @proposition_11_6_1_bobKey
#check @proposition_11_6_1_sharedSecretAgreement
#check @proposition_11_6_1_telephoneBookAgreement
#check @diffieHellman_sharedKey_agree
#check @DiffieHellmanParameters
#check @DiffieHellmanPublicKey
#check @Subgroup.zpowers
#check @orderOf

end DiscreteLog
