/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_4_Scheme
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Example_4_10_1

/-!
# Remark 4.10.4: deterministic encryption and the candidate-message comparison attack

Source (Shoup, §4.7 "The RSA cryptosystem"): if an eavesdropper knows Alice will send one of a few
*known candidate messages*, he can encrypt each candidate himself, intercept Alice's actual
ciphertext, compare, and so learn which message was sent. The attack works because the encryption
algorithm is deterministic; "any deterministic encryption algorithm will be vulnerable to this type
of attack". The remedy is "a probabilistic encryption algorithm", in the RSA case obtained by padding
the message with random bits before encrypting.

The deterministic and randomized scheme records, the candidate-injectivity side condition
`DeterministicCandidates`, the generic attack, the comparison step, the pigeonhole collision, and
the avoidance theorem are owned by `Ch4.Remark_4_10_4_Scheme`. The target states the atomic labeled
clauses (1)-(5) and cites the foundation owners below.

Labeled entries: (1) the comparison attack, that comparing the adversary's own encryption of each candidate with the
intercepted ciphertext identifies Alice's message; (2) the pigeonhole mechanism behind "any
deterministic encryption algorithm will be vulnerable"; (3) the comparison step yielding the sent
candidate from ciphertext equality; (4) the probabilistic remedy, the structural avoidance of a
single deterministic ciphertext rule; (5) the concrete RSA instance, applying (3) to
`Nat.rsaDeterministicScheme`. Every clause is stated flat in the `PublicKeyEncryption` namespace,
reusing the foundation owners.

Translation dictionary: an encryption scheme is a computation `encrypt : α → β` (deterministic) or
`encrypt : γ → α → β` (randomized, `γ` the randomness carrier); "the adversary can encrypt for himself
each candidate" is reproducibility of `scheme.encrypt`; "deterministic ⇒ vulnerable" is the bridge to
injectivity of the ciphertext map on the candidate set via `Set.InjOn`.
-/

namespace PublicKeyEncryption

universe u v w

/-- Remark 4.10.4 (1): the candidate-message comparison attack. Suppose the adversary knows that
Alice sends one of the known candidate messages in the finite set `C`, and the deterministic ciphertext
map is injective on `C` (`hC : DeterministicCandidates scheme C`). Then encrypting each candidate
himself and comparing with the intercepted ciphertext `scheme.encrypt m` of the sent candidate
`m ∈ C` identifies Alice's message: `m` is the unique candidate producing that ciphertext. -/
public theorem candidateAttack {α : Type u} {β : Type v}
    (scheme : DeterministicEncryptionScheme α β) (C : Finset α)
    (hC : DeterministicCandidates scheme C) {m : α} (hm : m ∈ C) :
    ∃! m' : α, m' ∈ C ∧ scheme.encrypt m' = scheme.encrypt m :=
  sorry

/-- Remark 4.10.4 (2): the mechanism of the attack is determinism. The adversary can encrypt each
candidate for himself because the ciphertext of a candidate does not depend on anything but the
message; consequently any deterministic encryption algorithm, applied to a candidate set whose
ciphertext space is smaller than the set of candidates, sends two distinct candidates to the same
ciphertext, so they cannot be distinguished by comparison and the attack's guess is not unique. This
is the precise sense in which "any deterministic encryption algorithm will be vulnerable to this
type of attack". -/
public theorem deterministicVulnerable {α : Type u} {β : Type v}
    (scheme : DeterministicEncryptionScheme α β) [Fintype β] (C : Finset α)
    (hcard : Fintype.card β < C.card) :
    ∃ m ∈ C, ∃ m' ∈ C, m ≠ m' ∧ scheme.encrypt m = scheme.encrypt m' :=
  sorry

/-- Remark 4.10.4 (3): the comparison step of the attack. If a candidate `m'` reproduces the
intercepted ciphertext `scheme.encrypt m` of the sent candidate `m ∈ C`, and the ciphertext map is
injective on `C`, then `m'` is the sent message; this is the equality the adversary's ciphertext
comparison yields. -/
public theorem deterministicReproducible {α : Type u} {β : Type v}
    (scheme : DeterministicEncryptionScheme α β) (C : Finset α)
    (hC : DeterministicCandidates scheme C) {m m' : α} (hm : m ∈ C)
    (hm' : m' ∈ C) (hcompare : scheme.encrypt m' = scheme.encrypt m) : m' = m :=
  sorry

/-- Remark 4.10.4 (4): the remedy is a probabilistic encryption algorithm. A randomized scheme whose
ciphertext genuinely depends on its randomness, in the sense that no single deterministic ciphertext
rule `f : α → β` reproduces `scheme.encrypt r m` for all random bits `r` and all messages `m`, is not
a deterministic algorithm in disguise: no single map `f : α → β` captures it. This records the
source's structural avoidance, "one must use a probabilistic encryption algorithm"; it is not a
claim that every randomized scheme is secure. -/
public theorem randomizedEncryptionAvoids {γ : Type u} {α : Type v} {β : Type w}
    (scheme : RandomizedEncryptionScheme γ α β)
    (h : ¬ ∃ f : α → β, ∀ r : γ, ∀ m : α, scheme.encrypt r m = f m) :
    ¬ IsDeterministic scheme :=
  sorry

/-- Remark 4.10.4 (5): the concrete RSA instance of the attack. For an RSA public key with exponent
`e` coprime to `(p * q).totient`, the scheme `Nat.rsaDeterministicScheme hcop` encrypts `α` as
`α ^ e` in `ZMod (p * q)`. If the known candidate set `C` is in injective position, the adversary
encrypting each candidate himself and comparing with the intercepted ciphertext determines which
candidate Alice encrypted. -/
public theorem rsaCandidateRecovery {p q e : ℕ} (hcop : e.Coprime (p * q).totient)
    (C : Finset (ZMod (p * q)))
    (hC : DeterministicCandidates (Nat.rsaDeterministicScheme hcop) C)
    {α : ZMod (p * q)} (hα : α ∈ C) :
    ∃! α' : ZMod (p * q), α' ∈ C ∧
      (Nat.rsaDeterministicScheme hcop).encrypt α' = (Nat.rsaDeterministicScheme hcop).encrypt α :=
  sorry

end PublicKeyEncryption

/-! Canonical owners and tools cited by this remark, recorded for reuse:

* `PublicKeyEncryption.DeterministicEncryptionScheme` and
  `PublicKeyEncryption.RandomizedEncryptionScheme` — the deterministic and randomized
  encryption-scheme data owners.
* `PublicKeyEncryption.DeterministicCandidates` — the candidate-injectivity condition, with the
  `Function.Injective` bridge `PublicKeyEncryption.deterministicCandidates_iff_injective`.
* `PublicKeyEncryption.candidateComparisonAttack` and
  `PublicKeyEncryption.deterministic_attempts_collide` — the foundation forms of the attack and of the
  pigeonhole mechanism underlying clause (2).
* `PublicKeyEncryption.randomized_avoids` and `PublicKeyEncryption.IsDeterministic.false_of_not_captured`
  — the foundation copies of clause (4).
* `Set.InjOn` — restriction of the ciphertext map to the candidate set, the defining form of
  `DeterministicCandidates`.
* `Nat.rsaDeterministicScheme` and `Nat.rsaDeterministicScheme_encrypt`: the concrete RSA scheme
  `α ↦ α ^ e` in `ZMod (p * q)` used by clause (5). -/

#check Set.InjOn
#check Function.Injective
#check PublicKeyEncryption.DeterministicEncryptionScheme
#check PublicKeyEncryption.RandomizedEncryptionScheme
#check PublicKeyEncryption.DeterministicCandidates
#check PublicKeyEncryption.deterministicCandidates_iff_injective
#check PublicKeyEncryption.deterministic_attempts_collide
#check PublicKeyEncryption.candidateAttack
#check PublicKeyEncryption.deterministicRecoversCandidate
#check PublicKeyEncryption.randomized_avoids
#check PublicKeyEncryption.IsDeterministic.false_of_not_captured
#check Nat.rsaDeterministicScheme
#check Nat.rsaDeterministicScheme_encrypt
#check PublicKeyEncryption.rsaCandidateRecovery
