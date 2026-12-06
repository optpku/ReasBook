/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_1_Parameters

/-!
# Diffie–Hellman public keys (foundation for the §11.3 key establishment protocol)

Source (Shoup, §11.3 *The Diffie–Hellman key establishment protocol*, Remark 11.6.3): a third party
provides a "telephone book" containing `p`, `q`, and `γ`, where `p` and `q` are primes with
`q ∣ (p - 1)` and `γ` generates a subgroup `G` of `Z_p^*` of order `q`. Alice posts her public key
`α = γ ^ x` with a secret exponent `x ∈ {0, …, q - 1}` chosen at random and never divulged; Bob
posts his public key `β = γ ^ y` the same way.

This module owns the reusable primitive datum of that passage: the bundled record
`DiscreteLog.DiffieHellmanPublicKey G`, which stores the source's generator `γ` (`generatedBy`), the
subgroup order `q` (`subgroupOrder`), a secret exponent (`secret`), the rendered public-key element
(`publicKey`, the source's `α`) and the defining equation `publicKey = generatedBy ^ secret`. It is
the concrete, source-specified data side of the item (a public key *is* the element `γ ^ x` together
with the exponent witness), so it is defined by a complete term and never by `sorry`. The subgroup
`G = ⟨γ⟩` reuses mathlib's `Subgroup.zpowers γ` rather than introducing a new carrier, and the
source's `Z_p^*` is the unit group `(ZMod p)ˣ` with `ZMod.isCyclic_units_prime` as the canonical
cyclicity anchor. The source's randomness and the following security discussion are protocol
context, recorded in docstrings only and not encoded as axioms or cost data.

Statements only; every theorem body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The source's public key `α = γ ^ x` for the §11.3 Diffie–Hellman protocol: a bundled record over
the ambient group `G` carrying the generating element `generatedBy` (the source's `γ`), the subgroup
order `subgroupOrder` (the source's `q`), the secret exponent `secret` (the source's random `x`),
and the public-key element `publicKey` (the source's `α`) together with the defining equation
`publicKey = generatedBy ^ secret`. The field `generatedBy_eq` records that the stored generator is
the source's `γ`, and `subgroupOrder_eq` that the stored order is the source's `q`; bundling `G` as
the only index keeps the canonical coercion `DiffieHellmanPublicKey G → G` a concrete instance. -/
structure DiffieHellmanPublicKey (G : Type u) [CommGroup G] where
  /-- The source's generator `γ`. -/
  generatedBy : G
  /-- The order of the generated subgroup `⟨γ⟩`: the source's prime `q`. -/
  subgroupOrder : ℕ
  /-- The secret exponent `x` (resp. `y`) chosen at random by the user. -/
  secret : ℕ
  /-- The rendered public-key element `α = γ ^ x` (resp. `β = γ ^ y`). -/
  publicKey : G
  /-- The defining equation of the source's public key: `publicKey = γ ^ secret`. -/
  isPublicKey : publicKey = generatedBy ^ secret

/-- The canonical constructor for the source's public key: for a generator `γ`, an order `q` and a
secret exponent `secret`, the public key `γ ^ secret` is built with all data fields filled by
concrete terms. This is the `def` companion required for the structure owner: it returns real data
(the rendered element `γ ^ secret`) and is not an instance declaration. -/
def DiffieHellmanPublicKey.ofSecret {G : Type u} [CommGroup G] (gamma : G) (q secret : ℕ) :
    DiffieHellmanPublicKey G where
  generatedBy := gamma
  subgroupOrder := q
  secret := secret
  publicKey := gamma ^ secret
  isPublicKey := rfl

/-- A public key is an element of the ambient group `G`: the canonical coercion exposes the stored
element `publicKey` (the source's `α`), so later §11.3 protocol items can write `β ^ x`, `α ^ y`
and `γ ^ (x * y)` as ordinary group powers. -/
instance instCoeDiffieHellmanPublicKey (G : Type u) [CommGroup G] :
    Coe (DiffieHellmanPublicKey G) G where
  coe u := u.publicKey

/-- The defining equation of the source's public key, as a public fact about the bundled datum:
`α = γ ^ x`, where `γ` is the stored generator and `x` the stored secret exponent. -/
theorem DiffieHellmanPublicKey.coe_eq_generatedBy_pow {G : Type u} [CommGroup G]
    (u : DiffieHellmanPublicKey G) :
    (u : G) = u.generatedBy ^ u.secret :=
  sorry

/-- The defining equation in terms of the source's own parameters: a public key built from `γ`, `q`
and a secret `x` is exactly `γ ^ x`. This recovers the literal sentence `α = γ ^ x` for a naked
secret exponent. -/
theorem DiffieHellmanPublicKey.coe_eq_generator_pow {G : Type u} [CommGroup G] (gamma : G)
    (q secret : ℕ) :
    (DiffieHellmanPublicKey.ofSecret gamma q secret : G) = gamma ^ secret :=
  sorry

/-- Every public key is an element of the source's subgroup `G = ⟨γ⟩`: the rendered element
`γ ^ secret` lies in `Subgroup.zpowers γ`. This is the source's requirement that a telephone-book
entry is "an element of the group `G`". -/
theorem DiffieHellmanPublicKey.mem_zpowers {G : Type u} [CommGroup G]
    (u : DiffieHellmanPublicKey G) :
    (u : G) ∈ Subgroup.zpowers u.generatedBy :=
  sorry

/-- Exponent-range consequence of the source's `x ∈ {0, …, q - 1}` together with `⟨γ⟩` of order
`q`: every public key satisfies `α ^ q = 1`. The hypothesis `orderOf γ = q` is the source's
statement that `γ` generates a subgroup of order `q`. -/
theorem DiffieHellmanPublicKey.pk_pow_q_eq_one {G : Type u} [CommGroup G]
    (u : DiffieHellmanPublicKey G) (hq : orderOf u.generatedBy = u.subgroupOrder) :
    (u : G) ^ u.subgroupOrder = 1 :=
  sorry

/-- Bundled/naked correspondence for the defining equation: for a public key `u`, the stored field
equation `publicKey = generatedBy ^ secret` is equivalent to the source's naked statement
`u = γ ^ u.secret`. This is the `_iff`/spec surface that lets a user bind a naked element `α` and an
exponent `x` with the same defining equation. -/
theorem DiffieHellmanPublicKey.isPublicKey_iff {G : Type u} [CommGroup G]
    (u : DiffieHellmanPublicKey G) :
    u.publicKey = u.generatedBy ^ u.secret ↔ (u : G) = u.generatedBy ^ u.secret :=
  sorry

/-- Uniqueness of the rendered public key for a fixed secret exponent and generator: two public keys
with the same generator and the same secret exponent render the same element. This is the source's
deterministic function `x ↦ γ ^ x`. -/
theorem DiffieHellmanPublicKey.publicKey_eq_of_secret_eq {G : Type u} [CommGroup G]
    (u v : DiffieHellmanPublicKey G) (hg : u.generatedBy = v.generatedBy)
    (h : u.secret = v.secret) :
    (u : G) = (v : G) :=
  sorry

/-- The complete property bundle for the source's public key: a key built from a generator `γ`
generating a subgroup of order `q` satisfies simultaneously `α = γ ^ x`, `α ∈ ⟨γ⟩` and `α ^ q = 1`.
This spec lemma exposes the several defining conditions of the item together for later protocol
proofs. -/
theorem DiffieHellmanPublicKey.spec {G : Type u} [CommGroup G] (u : DiffieHellmanPublicKey G)
    (hq : orderOf u.generatedBy = u.subgroupOrder) :
    (u : G) = u.generatedBy ^ u.secret ∧ (u : G) ∈ Subgroup.zpowers u.generatedBy ∧
      (u : G) ^ u.subgroupOrder = 1 :=
  ⟨DiffieHellmanPublicKey.coe_eq_generatedBy_pow u,
    DiffieHellmanPublicKey.mem_zpowers u,
    DiffieHellmanPublicKey.pk_pow_q_eq_one u hq⟩

/-! ### The naked key map `s ↦ γ ^ s` on the exponent range `Fin q`

The source's public keys `α = γ ^ x`, `β = γ ^ y` are group elements `γ` raised to a secret exponent
in `{0, …, q - 1}`. The bundled record above pairs such an element with its exponent witness; the
definitions below own the naked element itself, so that constructions and protocol statements can
refer to the published value directly. -/

/-- The naked Diffie–Hellman public key of a secret exponent `s ∈ {0, …, q - 1}`
(`Fin q` is exactly that range): the element `γ ^ s`. Neither the generator `γ` nor the order `q`
is canonical, so both stay explicit parameters. -/
def publicKey {G : Type u} [Monoid G] (gamma : G) (q : ℕ) (s : Fin q) : G :=
  gamma ^ (s : ℕ)

/-- The naked public key is definitionally the source's monomial `γ ^ s`. -/
theorem publicKey_eq_pow {G : Type u} [Monoid G] (gamma : G) (q : ℕ) (s : Fin q) :
    publicKey gamma q s = gamma ^ (s : ℕ) :=
  rfl

/-- A naked public key is the rendered element of the corresponding bundled public key. -/
theorem publicKey_eq_ofSecret {G : Type u} [CommGroup G] (gamma : G) (q : ℕ) (s : Fin q) :
    publicKey gamma q s = (DiffieHellmanPublicKey.ofSecret gamma q (s : ℕ) : G) :=
  sorry

/-- A naked public key lies in the source's subgroup `⟨γ⟩`. -/
theorem publicKey_mem {G : Type u} [Group G] (gamma : G) (q : ℕ) (s : Fin q) :
    publicKey gamma q s ∈ Subgroup.zpowers gamma :=
  sorry

/-- Characterisation of the naked public keys: an element of `G` is a power `γ ^ s` with
`s ∈ {0, …, q - 1}` exactly when it lies in the subgroup `⟨γ⟩`. -/
theorem publicKey_mem_iff {G : Type u} [Group G] (gamma : G) (q : ℕ) (h : G) :
    (∃ s : Fin q, publicKey gamma q s = h) ↔ h ∈ Subgroup.zpowers gamma :=
  sorry

/-- The secret exponent of a naked public key is in the source's range `{0, …, q - 1}`. -/
theorem publicKey_secret_lt {G : Type u} [Monoid G] (gamma : G) (q : ℕ) (s : Fin q) :
    (s : ℕ) < q :=
  s.isLt

/-- The naked public key with the telephone-book parameters `(p, q, γ)`: `γ ^ s`. -/
def publicKeyWithParameters {G : Type u} [CommGroup G] (Q : DiffieHellmanParameters G)
    (s : Fin Q.q) : G :=
  publicKey Q.generator Q.q s

/-- The parameterized naked key is the source's `γ ^ s` computed from the fixed generator. -/
theorem publicKeyWithParameters_eq_pow {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (s : Fin Q.q) :
    publicKeyWithParameters Q s = Q.generator ^ (s : ℕ) :=
  rfl

/-- The parameterized naked key lies in the subgroup generated by the telephone-book generator. -/
theorem publicKeyWithParameters_mem {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (s : Fin Q.q) :
    publicKeyWithParameters Q s ∈ Subgroup.zpowers Q.generator :=
  sorry

/-- The two participants' secret exponents `(x, y) ∈ Fin q × Fin q`, the source's pairs in
`{0, …, q - 1} × {0, …, q - 1}`. The pair is plain `Fin` data; `γ` and `q` are kept explicit to
mirror the key-generation context. -/
def keyPair {G : Type u} (gamma : G) (q : ℕ) (x y : Fin q) : Fin q × Fin q :=
  (x, y)

/-- The secret pair with the telephone-book parameters `(p, q, γ)`. -/
def keyPairWithParameters {G : Type u} [CommGroup G] (Q : DiffieHellmanParameters G)
    (x y : Fin Q.q) : Fin Q.q × Fin Q.q :=
  keyPair Q.generator Q.q x y

/-- The pair carries Alice's secret exponent as its first component. -/
theorem keyPair_alice {G : Type u} (gamma : G) (q : ℕ) (x y : Fin q) :
    (keyPair gamma q x y).1 = x :=
  rfl

/-- The pair carries Bob's secret exponent as its second component. -/
theorem keyPair_bob {G : Type u} (gamma : G) (q : ℕ) (x y : Fin q) :
    (keyPair gamma q x y).2 = y :=
  rfl

/-- Alice's key `α = γ ^ x` for the packed secret pair is the naked public key of her exponent. -/
theorem publicKey_keyPair_fst {G : Type u} [Monoid G] (gamma : G) (q : ℕ)
    (x y : Fin q) :
    publicKey gamma q (keyPair gamma q x y).1 = gamma ^ (x : ℕ) :=
  rfl

/-- Bob's key `β = γ ^ y` for the packed secret pair is the naked public key of his exponent. -/
theorem publicKey_keyPair_snd {G : Type u} [Monoid G] (gamma : G) (q : ℕ)
    (x y : Fin q) :
    publicKey gamma q (keyPair gamma q x y).2 = gamma ^ (y : ℕ) :=
  rfl

end DiscreteLog
