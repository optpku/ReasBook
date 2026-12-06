/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_3_KEYGEN
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_1_Parameters

/-!
# The Diffie–Hellman shared secret key (foundation for Proposition 11.6.1, §11.3)

Source (Shoup, §11.3 *The Diffie–Hellman key establishment protocol*, Proposition 11.6.1): to
establish a shared key known only between them, Alice retrieves Bob's public key `β` from the
telephone book and computes `κA := β ^ x`, while Bob retrieves Alice's public key `α` and computes
`κB := α ^ y`. Here `α = γ ^ x` and `β = γ ^ y` for the users' secret exponents `x`, `y`, and `γ`
generates a subgroup `G` of `Z_p^*`. The source observes

`κA = β ^ x = (γ ^ y) ^ x = γ ^ (x * y) = (γ ^ x) ^ y = α ^ y = κB`

and hence Alice and Bob share the same secret key `κ := κA = κB`.

This module owns the reusable primitive of the item: the bundled datum
`DiscreteLog.DiffieHellmanSharedKey G`, which stores the two public keys and their secret exponents
and renders the source's shared value `γ ^ (x * y)` (`sharedValue`, the source's `κ`), together with
the two one-sided computation lemmas `AliceKey`/`BobKey` and the agreement theorem `κA = κB`. Every
non-`Prop` datum is a concrete group power computed from the stored exponents, so it is defined by a
complete term and never by `sorry`; only the `Prop`-valued companion lemmas are deferred. The
generic surface is a `CommGroup` (this is the only group structure the source's manipulation uses),
with `(ZMod p)ˣ` obtained by instantiation at the §11.3 telephone-book site.

Statements only; every theorem body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The source's shared secret key `κ := κA = κB` of Proposition 11.6.1: bundled over the ambient
`CommGroup G` with the generator `γ`, Alice's public key `α = γ ^ x` (`alicePublicKey`) with her
secret exponent `x` (`aliceSecret`), Bob's public key `β = γ ^ y` (`bobPublicKey`) with his secret
exponent `y` (`bobSecret`), and the rendered shared value `sharedValue` (the source's `κ`). The two
`is*Key` fields record that `sharedValue = γ ^ (x * y)`, which is the middle term `γ ^ (x * y)` of
the source's chain of equalities; both users' `κA` and `κB` are recovered from it by the agreement
lemmas below. The generator and the two secret exponents are noncanonical choices, so they stay
explicit fields of a bundled `structure`, never a class. -/
structure DiffieHellmanSharedKey (G : Type u) [CommGroup G] where
  /-- The source's generator `γ`. -/
  generatedBy : G
  /-- Alice's secret exponent `x = log_γ α`. -/
  aliceSecret : ℕ
  /-- Alice's public key `α = γ ^ x`. -/
  alicePublicKey : G
  /-- Bob's secret exponent `y = log_γ β`. -/
  bobSecret : ℕ
  /-- Bob's public key `β = γ ^ y`. -/
  bobPublicKey : G
  /-- The rendered shared value `κ = γ ^ (x * y)`. -/
  sharedValue : G
  /-- Alice's public key is the source's `α = γ ^ x` (from the shared exponent `x`). -/
  isAliceKey : alicePublicKey = generatedBy ^ aliceSecret
  /-- Bob's public key is the source's `β = γ ^ y` (from the shared exponent `y`). -/
  isBobKey : bobPublicKey = generatedBy ^ bobSecret
  /-- The defining equation of the shared value: `κ = γ ^ (x * y)`. -/
  isSharedValue : sharedValue = generatedBy ^ (aliceSecret * bobSecret)

/-- The canonical constructor for the source's shared secret key: for a generator `γ` and secret
exponents `x`, `y`, this builds `α = γ ^ x`, `β = γ ^ y` and `κ = γ ^ (x * y)` with every field
filled by a concrete term. This is the `def` companion required for the structure owner: it returns
real data and is not an instance declaration. -/
def DiffieHellmanSharedKey.ofSecrets {G : Type u} [CommGroup G] (gamma : G) (x y : ℕ) :
    DiffieHellmanSharedKey G where
  generatedBy := gamma
  aliceSecret := x
  alicePublicKey := gamma ^ x
  bobSecret := y
  bobPublicKey := gamma ^ y
  sharedValue := gamma ^ (x * y)
  isAliceKey := rfl
  isBobKey := rfl
  isSharedValue := rfl

/-- Proposition 11.6.1 (1) (Alice's side of the chain): Alice's computed key `κA = β ^ x` equals the
shared value `γ ^ (x * y)`, using Bob's public key `β = γ ^ y`. This is the segment
`κA = β ^ x = (γ ^ y) ^ x = γ ^ (x * y)` of the source's chain of equalities. -/
theorem DiffieHellmanSharedKey.aliceKey {G : Type u} [CommGroup G] (S : DiffieHellmanSharedKey G) :
    S.bobPublicKey ^ S.aliceSecret = S.sharedValue :=
  sorry

/-- Proposition 11.6.1 (2) (Bob's side of the chain): Bob's computed key `κB = α ^ y` equals the
shared value `γ ^ (x * y)`, using Alice's public key `α = γ ^ x`. This is the segment
`γ ^ (x * y) = (γ ^ x) ^ y = α ^ y = κB` of the source's chain of equalities. -/
theorem DiffieHellmanSharedKey.bobKey {G : Type u} [CommGroup G] (S : DiffieHellmanSharedKey G) :
    S.alicePublicKey ^ S.bobSecret = S.sharedValue :=
  sorry

/-- Proposition 11.6.1 (3) (agreement): Alice and Bob share the same secret key,
`κA = β ^ x = κB = α ^ y`. This is the source's conclusion `κA = κB`, obtained by chaining the two
one-sided computations through the common value `γ ^ (x * y)`. -/
theorem DiffieHellmanSharedKey.aliceKey_eq_bobKey {G : Type u} [CommGroup G]
    (S : DiffieHellmanSharedKey G) :
    S.bobPublicKey ^ S.aliceSecret = S.alicePublicKey ^ S.bobSecret :=
  sorry

/-- Proposition 11.6.1 (3), in the source's notation: for a generator `γ` and secret exponents
`x`, `y`, the two computed keys `(γ ^ y) ^ x` (Alice) and `(γ ^ x) ^ y` (Bob) coincide. This
recovers the source's equation `(γ ^ y) ^ x = (γ ^ x) ^ y` for naked exponents, independent of any
bundling. -/
theorem diffieHellman_sharedKey_agree {G : Type u} [CommGroup G] (gamma : G) (x y : ℕ) :
    (gamma ^ y) ^ x = (gamma ^ x) ^ y :=
  sorry

end DiscreteLog
