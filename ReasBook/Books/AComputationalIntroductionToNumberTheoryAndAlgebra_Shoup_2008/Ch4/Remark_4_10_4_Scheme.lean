/-
Authors: Yankun Wang
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Nontrivial.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Example_4_10_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_10_2

/-!
# Public-key encryption schemes: determinism and the candidate-message comparison attack

Shoup §4.7 ("The RSA cryptosystem"), Remark 4.10.4, records that if an eavesdropper knows Alice's
message is one of a few known candidate messages, he can encrypt each candidate himself, intercept
the ciphertext, and compare, thereby learning which candidate was sent. The source attributes the
attack to *determinism*: "any deterministic encryption algorithm will be vulnerable to this type of
attack". The suggested avoidance mechanism is a *probabilistic* encryption algorithm, in the RSA
case obtained by padding the message with random bits before encrypting.

This item-owned foundation module owns the primitive objects of that discussion, so later security
items import them directly rather than the full remark file:

* `DeterministicEncryptionScheme α β` — a deterministic algorithm as a ciphertext map
  `encrypt : α → β` (a `Type`-valued data owner: the algorithm is genuinely a computation);
* `RandomizedEncryptionScheme γ α β` — a probabilistic algorithm, whose ciphertext depends on both
  a randomness value `r : γ` and the message `m : α`;
* `IsDeterministic` — the honest `Prop` predicate that a randomized scheme is in fact independent of
  its randomness source, i.e. is a deterministic algorithm in disguise;
* `DeterministicCandidates` — the source's side condition that distinct candidates have distinct
  ciphertexts, stated as injectivity `Set.InjOn scheme.encrypt C` of the ciphertext map on the
  candidate set, with a `Function.Injective` bridge and a pigeonhole collision theorem;
* the attack theorem `candidateComparisonAttack` and `deterministicRecoversCandidate`, which state
  that comparing encryptions identifies the sent message;
* `randomized_avoids` and `IsDeterministic.false_of_not_captured`, the structural form of "one must
  use a probabilistic encryption algorithm": a scheme whose ciphertext genuinely depends on the
  random bits is not captured by a fixed deterministic rule, and conversely is not deterministic.

The surrounding prose is deliberately not encoded: the general warning that security is "subtle"
and "well beyond the scope of this text" and the discussion of actual (more complicated) RSA
implementations have no model here, and no fake probability/complexity foundation (IND games,
advantage, negligibility) is introduced. Statements only; every proof body is `:= sorry`.
-/

public section

namespace PublicKeyEncryption

universe u v w

/-- Remark 4.10.4 (data owner): a *deterministic* public-key encryption algorithm, stored as the
computable ciphertext map `encrypt : α → β` sending a message `m : α` to its ciphertext
`scheme.encrypt m : β`. Determinism is exactly the fact that this is a single-valued function, which
is what makes the candidate-message comparison attack possible. The public key is implicit in the
chosen map (an adversary holding it can evaluate `encrypt` himself). -/
structure DeterministicEncryptionScheme (α : Type u) (β : Type v) where
  /-- The deterministic encryption rule `m ↦ c` taking a message to its ciphertext. -/
  encrypt : α → β

namespace DeterministicEncryptionScheme

/-- Constructor-facing companion for `DeterministicEncryptionScheme`: package a raw ciphertext map
`f : α → β` as a deterministic encryption scheme. This is the primitive entry point for concrete
instances (e.g. a toy scheme or the RSA map `m ↦ (m : ZMod n) ^ e`); it is a plain `def`, never a
registered instance. -/
def mkDeterministic (f : α → β) : DeterministicEncryptionScheme α β :=
  ⟨f⟩

/-- Definitional companion for `mkDeterministic`: the ciphertext of a packaged map is the map
applied to the message, so downstream users can unfold a concrete scheme through this named `_apply`
lemma instead of the record projection. -/
@[simp]
theorem encrypt_apply (f : α → β) (m : α) : (mkDeterministic f).encrypt m = f m :=
  sorry

end DeterministicEncryptionScheme

/-- Remark 4.10.4 (data owner): a *probabilistic* (randomized) public-key encryption algorithm, the
source's "probabilistic encryption algorithm". Its ciphertext is a function of both a randomness
value `r : γ` (the source's random bits) and the message `m : α`; the randomness carrier `γ` with a
nontrivial structure is what lets two encryptions of the same message differ. For example, the
source's "padding the message with random bits before encrypting" is `encrypt r m := f (m, r)` for
the underlying deterministic map `f` on padded messages. -/
structure RandomizedEncryptionScheme (γ : Type u) (α : Type v) (β : Type w) where
  /-- The randomized encryption rule `(r, m) ↦ c` taking random bits and a message to a
  ciphertext. -/
  encrypt : γ → α → β

namespace RandomizedEncryptionScheme

/-- Constructor-facing companion for `RandomizedEncryptionScheme`: package a raw map
`g : γ → α → β` as a randomized scheme. This is the primitive entry point used by concrete
constructions (in particular the padded-RSA form `(r, m) ↦ f (m, r)`); it is a plain `def`, never a
registered instance. -/
def mkRandomized (g : γ → α → β) : RandomizedEncryptionScheme γ α β :=
  ⟨g⟩

/-- Definitional companion for `mkRandomized`: the ciphertext of a packaged map is the map applied
to the randomness and the message. -/
@[simp]
theorem encrypt_apply (g : γ → α → β) (r : γ) (m : α) :
    (mkRandomized g).encrypt r m = g r m :=
  sorry

end RandomizedEncryptionScheme

/-- Remark 4.10.4: `IsDeterministic scheme` records that a randomized encryption scheme is in fact
deterministic, i.e. its ciphertext does not depend on the randomness value. This is the honest
`Prop` bridge between the randomized layer `RandomizedEncryptionScheme` and the deterministic layer
`DeterministicEncryptionScheme`, and is exactly the hypothesis under which the candidate comparison
attack consumes a probabilistic scheme: the attack applies precisely to those schemes that fail it.
The predicate is intended as an explicit hypothesis, not a typeclass. -/
def IsDeterministic (scheme : RandomizedEncryptionScheme γ α β) : Prop :=
  ∀ r r' : γ, ∀ m : α, scheme.encrypt r m = scheme.encrypt r' m

/-- Companion projection for `IsDeterministic`: a deterministic randomized scheme yields the same
ciphertext through any two randomness values, the unwinding of the defining clause for use as a
rewrite/application lemma. -/
theorem IsDeterministic.encrypt_eq {scheme : RandomizedEncryptionScheme γ α β}
    (h : IsDeterministic scheme) (r r' : γ) (m : α) : scheme.encrypt r m = scheme.encrypt r' m :=
  sorry

/-- Remark 4.10.4: `DeterministicCandidates scheme C` is the side condition under which the
candidate-message comparison attack succeeds: the deterministic ciphertext map is injective on the
known candidate set `C`, i.e. distinct candidates have distinct ciphertexts. An adversary who
encrypts every candidate himself therefore finds exactly one candidate reproducing the intercepted
ciphertext. This is the canonical `Set.InjOn` surface of the source's "few, known, candidate
messages"; it is an explicit `Prop` hypothesis, not a typeclass. -/
def DeterministicCandidates (scheme : DeterministicEncryptionScheme α β) (C : Finset α) : Prop :=
  Set.InjOn scheme.encrypt (C : Set α)

/-- Companion unwinding of `DeterministicCandidates`: distinct candidates get distinct
ciphertexts. -/
theorem DeterministicCandidates.encrypt_ne {scheme : DeterministicEncryptionScheme α β}
    {C : Finset α} (hC : DeterministicCandidates scheme C) {m m' : α} (hm : m ∈ C)
    (hm' : m' ∈ C) (h : scheme.encrypt m = scheme.encrypt m') : m = m' :=
  sorry

/-- Constructor for `DeterministicCandidates`: a ciphertext map injective on the candidate set
yields the source's side condition. -/
theorem DeterministicCandidates.of_injOn (scheme : DeterministicEncryptionScheme α β)
    (C : Finset α)
    (h : ∀ m ∈ C, ∀ m' ∈ C, scheme.encrypt m = scheme.encrypt m' → m = m') :
    DeterministicCandidates scheme C :=
  sorry

/-- Remark 4.10.4: the candidate-message comparison attack. If the ciphertext map of a deterministic
scheme is injective on the known candidate set `C`, then an adversary who encrypts the candidates
himself and intercepts the ciphertext `scheme.encrypt m` of a sent candidate `m ∈ C`
determines the sent message: the only candidate producing the intercepted ciphertext is `m`
itself. -/
theorem candidateComparisonAttack (scheme : DeterministicEncryptionScheme α β) (C : Finset α)
    (hC : DeterministicCandidates scheme C) {m : α} (hm : m ∈ C) :
    ∃! m' : α, m' ∈ C ∧ scheme.encrypt m' = scheme.encrypt m :=
  sorry

/-- The comparison step of the attack: if a candidate `m'` reproduces the ciphertext of the sent
candidate `m`, then it is the sent message. This is what makes "simply comparing encryptions" decide
which message Alice encrypted. -/
theorem deterministicRecoversCandidate (scheme : DeterministicEncryptionScheme α β)
    (C : Finset α)
    (hC : DeterministicCandidates scheme C) {m m' : α} (hm : m ∈ C) (hm' : m' ∈ C)
    (hc : scheme.encrypt m' = scheme.encrypt m) : m' = m :=
  sorry

/-- Remark 4.10.4 (mechanism): the candidate-injectivity side condition is exactly injectivity of
the ciphertext map viewed as a function on the subtype of candidates. This is the canonical
`Function.Injective` bridge of `DeterministicCandidates`. -/
theorem deterministicCandidates_iff_injective {scheme : DeterministicEncryptionScheme α β}
    (C : Finset α) :
    DeterministicCandidates scheme C ↔
      Function.Injective (fun m : {m // m ∈ C} ↦ scheme.encrypt m.1) :=
  sorry

/-- Remark 4.10.4 (mechanism): pigeonhole form of "any deterministic encryption algorithm will be
vulnerable to this type of attack". If the ciphertext space `β` has fewer elements than the known
candidate set `C`, two distinct candidates share a ciphertext, so their encryptions cannot be told
apart by comparison and the side condition `DeterministicCandidates` must fail. -/
theorem deterministic_attempts_collide (scheme : DeterministicEncryptionScheme α β)
    [Fintype β] (C : Finset α) (hcard : Fintype.card β < C.card) :
    ∃ m ∈ C, ∃ m' ∈ C, m ≠ m' ∧ scheme.encrypt m = scheme.encrypt m' :=
  sorry

/-- Remark 4.10.4 (avoidance, determinism form): "to avoid this type of attack, one must use a
probabilistic encryption algorithm". A scheme that is not deterministic cannot be captured as a
deterministic scheme: there is no ciphertext map `f : α → β` reproducing `scheme.encrypt` for every
randomness value, which is exactly the comparison-attack surface a deterministic algorithm exposes.
This is the structural content of the remedy, not a claim of IND-CPA security. -/
theorem randomized_avoids (scheme : RandomizedEncryptionScheme γ α β)
    (h : ¬ IsDeterministic scheme) :
    ¬ ∃ f : α → β, ∀ r : γ, ∀ m : α, scheme.encrypt r m = f m :=
  sorry

/-- Remark 4.10.4 (avoidance, source-facing form): a randomized scheme whose ciphertext genuinely
depends on the random bits supplied to it, in the sense that no fixed deterministic ciphertext rule
agrees with it, is not deterministic. Such a scheme cannot be attacked by encrypting the candidates
once and comparing with a single intercepted ciphertext, because the adversary's own encryptions
depend on random bits he does not share with Alice. This records the source's remedy "one must use
a probabilistic encryption algorithm", not a claim of full security. -/
theorem IsDeterministic.false_of_not_captured (scheme : RandomizedEncryptionScheme γ α β)
    (h : ¬ ∃ f : α → β, ∀ r : γ, ∀ m : α, scheme.encrypt r m = f m) :
    ¬ IsDeterministic scheme :=
  sorry

end PublicKeyEncryption

namespace Nat

/-- Remark 4.10.4 (RSA data owner): the concrete deterministic RSA scheme of Example 4.10.1, whose
ciphertext map is `α ↦ α ^ e` on `ZMod (p * q)`, i.e. `Nat.rsaEncrypt e` from Algorithm 4.10.2. The
validity hypothesis `hcop : e.Coprime (p * q).totient` on the public exponent is carried as an
explicit parameter, so the scheme is available whenever the source's RSA key is well formed. -/
def rsaDeterministicScheme {p q e : ℕ} (hcop : e.Coprime (p * q).totient) :
    PublicKeyEncryption.DeterministicEncryptionScheme (ZMod (p * q)) (ZMod (p * q)) :=
  PublicKeyEncryption.DeterministicEncryptionScheme.mkDeterministic (Nat.rsaEncrypt e)

/-- Companion for `Nat.rsaDeterministicScheme`: its ciphertext of a message `α` is the RSA
encryption `α ^ e`, so clause (5) of Remark 4.10.4 can be read as a comparison of powers. -/
theorem rsaDeterministicScheme_encrypt {p q e : ℕ} (hcop : e.Coprime (p * q).totient)
    (α : ZMod (p * q)) :
    (rsaDeterministicScheme hcop).encrypt α = α ^ e :=
  sorry

end Nat

end
