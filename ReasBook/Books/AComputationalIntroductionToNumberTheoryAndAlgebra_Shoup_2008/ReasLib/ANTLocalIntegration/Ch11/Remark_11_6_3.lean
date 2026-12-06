/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_3_KEYGEN

/-!
# Remark 11.6.3 (§11.3): Alice's and Bob's Diffie–Hellman public keys

Source (Shoup, §11.3 *The Diffie–Hellman key establishment protocol*): to use the system, Alice
posts her public key in the telephone book, of the form `α = γ ^ x`, where `x ∈ {0, …, q - 1}` is
chosen by Alice at random and is her secret key, which she never divulges. Likewise Bob posts his
public key `β = γ ^ y`, where `y ∈ {0, …, q - 1}` is chosen by Bob at random and is his secret key.

Formalization map. The telephone-book parameters `(p, q, γ)` with `orderOf γ = q` are owned by
`DiscreteLog.DiffieHellmanParameters`, and the naked key map `s ↦ γ ^ s` on the source's exponent
range `Fin q = {0, …, q - 1}` is owned by `DiscreteLog.publicKey` (module
`Ch11.Remark_11_6_3_KEYGEN`); `Subgroup.zpowers γ` is the subgroup `G = ⟨γ⟩` of `Z_p^*`. The
labeled entry `remark_11_6_3_publicKeys` is the two published telephone-book entries `(α, β)` as a
pair of group elements, thin bridges to `publicKeyWithParameters`; the component maps
`remark_11_6_3_alicePublicKey` and `_bobPublicKey` publish the individual keys. The secret keys
`x, y ∈ {0, …, q - 1}` are the `Fin Q.q` inputs themselves, and paired secrets are owned directly by
`DiscreteLog.keyPairWithParameters` (with `keyPair_alice`/`keyPair_bob`). Companions record
`α = γ ^ x`, `β = γ ^ y`, and membership in `⟨γ⟩`.

"Chosen at random" is protocol prose about how the exponents are selected; this remark asserts no
distributional or independence law. "Never divulges" is protocol context recorded only here, not a
theorem.

Statements only; every theorem body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Remark 11.6.3: the two published telephone-book entries `(α, β)` for Alice's secret exponent
`x : Fin Q.q` and Bob's secret exponent `y : Fin Q.q`, namely `(γ ^ x, γ ^ y)` for the fixed
generator `γ` and subgroup order `q` of the telephone book. -/
def remark_11_6_3_publicKeys {G : Type u} [CommGroup G] (Q : DiffieHellmanParameters G)
    (x y : Fin Q.q) : G × G :=
  (publicKeyWithParameters Q x, publicKeyWithParameters Q y)

/-- Remark 11.6.3: Alice posts her public key `α = γ ^ x`, the fixed generator `γ` raised to her
secret exponent `x ∈ {0, …, q - 1}` (`x : Fin Q.q`). -/
def remark_11_6_3_alicePublicKey {G : Type u} [CommGroup G] (Q : DiffieHellmanParameters G)
    (x : Fin Q.q) : G :=
  publicKeyWithParameters Q x

/-- Remark 11.6.3: Bob posts his public key `β = γ ^ y`, the fixed generator `γ` raised to his
secret exponent `y ∈ {0, …, q - 1}` (`y : Fin Q.q`). -/
def remark_11_6_3_bobPublicKey {G : Type u} [CommGroup G] (Q : DiffieHellmanParameters G)
    (y : Fin Q.q) : G :=
  publicKeyWithParameters Q y

/-- Remark 11.6.3: the published pair exposes both source formulas at once, `α = γ ^ x` and
`β = γ ^ y`, for the fixed generator `γ`. -/
theorem remark_11_6_3_publicKeys_spec {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (x y : Fin Q.q) :
    (remark_11_6_3_publicKeys Q x y).1 = Q.generator ^ (x : ℕ) ∧
      (remark_11_6_3_publicKeys Q x y).2 = Q.generator ^ (y : ℕ) :=
  sorry

/-- Remark 11.6.3: Alice's entry in the published pair is `α = γ ^ x`. -/
theorem remark_11_6_3_publicKeys_fst {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (x y : Fin Q.q) :
    (remark_11_6_3_publicKeys Q x y).1 = remark_11_6_3_alicePublicKey Q x :=
  sorry

/-- Remark 11.6.3: Bob's entry in the published pair is `β = γ ^ y`. -/
theorem remark_11_6_3_publicKeys_snd {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (x y : Fin Q.q) :
    (remark_11_6_3_publicKeys Q x y).2 = remark_11_6_3_bobPublicKey Q y :=
  sorry

/-- Remark 11.6.3: Alice's posted key is `α = γ ^ x`. -/
theorem remark_11_6_3_alicePublicKey_eq {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (x : Fin Q.q) :
    remark_11_6_3_alicePublicKey Q x = Q.generator ^ (x : ℕ) :=
  sorry

/-- Remark 11.6.3: Bob's posted key is `β = γ ^ y`. -/
theorem remark_11_6_3_bobPublicKey_eq {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (y : Fin Q.q) :
    remark_11_6_3_bobPublicKey Q y = Q.generator ^ (y : ℕ) :=
  sorry

/-- Remark 11.6.3: Alice's posted key `α = γ ^ x` is an element of the subgroup `G = ⟨γ⟩`. -/
theorem remark_11_6_3_alicePublicKey_mem {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (x : Fin Q.q) :
    remark_11_6_3_alicePublicKey Q x ∈ Subgroup.zpowers Q.generator :=
  sorry

/-- Remark 11.6.3: Bob's posted key `β = γ ^ y` is an element of the subgroup `G = ⟨γ⟩`. -/
theorem remark_11_6_3_bobPublicKey_mem {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (y : Fin Q.q) :
    remark_11_6_3_bobPublicKey Q y ∈ Subgroup.zpowers Q.generator :=
  sorry

/-- Remark 11.6.3: presented as the source's telephone-book entry, Alice's data is the element
`γ ^ x` published together with its secret exponent `x`; this is the bundled public-key record
`DiffieHellmanPublicKey.ofSecret γ q x`. -/
theorem remark_11_6_3_alicePublicKey_bundled {G : Type u} [CommGroup G]
    (Q : DiffieHellmanParameters G) (x : Fin Q.q) :
    ((DiffieHellmanPublicKey.ofSecret Q.generator Q.q (x : ℕ) : DiffieHellmanPublicKey G) : G) =
      remark_11_6_3_alicePublicKey Q x :=
  sorry

end DiscreteLog

@[expose] public section
noncomputable section
namespace DiscreteLog
open scoped ENNReal

/-- Independent uniform secrets and their published group elements. -/
def sourceKeyPairLaw {G : Type*} [CommGroup G] (params : DiffieHellmanParameters G)
    (hq : 0 < params.q) : PMF (Fin params.q × Fin params.q) := by
  letI : Nonempty (Fin params.q) := ⟨⟨0, hq⟩⟩
  exact PMF.uniformOfFintype _

theorem sourcePublicKeyPairLaw {G : Type*} [CommGroup G] (params : DiffieHellmanParameters G)
    (hq : 0 < params.q) (a b : G)
    (ha : a ∈ Subgroup.zpowers params.generator) (hb : b ∈ Subgroup.zpowers params.generator) :
    ((sourceKeyPairLaw params hq).map
      (fun xy => remark_11_6_3_publicKeys params xy.1 xy.2)) (a,b) =
      (params.q : ℝ≥0∞)⁻¹ * (params.q : ℝ≥0∞)⁻¹ :=
  sorry

end DiscreteLog
end
