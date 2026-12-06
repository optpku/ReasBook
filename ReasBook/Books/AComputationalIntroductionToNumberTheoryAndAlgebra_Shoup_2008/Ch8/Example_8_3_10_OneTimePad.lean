/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_5_ConditionalDistribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_10_UniformShift
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# One-time pad encryption data and security

Reusable owners behind Example 8.25 of §8.3 (item `Example 8.3.10`). A secret pad
`W : Ω → G` is uniformly distributed over a finite additive group `G`, `Z : Ω → U` is a message
source on a finite value set `U`, and `σ : U → G` is the encoding transformation. The ciphertext
is `Y := W + σ ∘ Z`; decryption subtracts the pad and applies `σ⁻¹`.

The owners are:

* `OneTimePad.Encryption`, the concrete encryption and decryption data;
* `OneTimePad.Encryption.decrypt_cipher`, `Z = σ⁻¹ (Y - W)` for an invertible encoding;
* `OneTimePad.cipher_indep_source`, one-time-pad security;
* `OneTimePad.uniformCipher`, the uniform distribution of the ciphertext `Y`;
* `OneTimePad.padReuse_difference`, the pad-reuse correlation `Y - Y' = σ Z - σ Z'`;
* `OneTimePad.example_cipher_fiber`, the explicit 1000-message / 2-message two-message example:
  the compatible-message identity `σ u = t - t' + σ u'`.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

@[expose] public section

namespace ProbabilityTheory

namespace OneTimePad

universe u v w

variable {G : Type v} [AddCommGroup G] [MeasurableSpace G]
variable {U : Type w} [MeasurableSpace U] [DiscreteMeasurableSpace U]
variable {Ω : Type u} [MeasurableSpace Ω]

/-- The one-time pad encryption data: the secret pad `W`, the message source `Z`, the injective
encoding `σ` of messages as group elements, and the ciphertext `Y = W + σ ∘ Z`. -/
structure Encryption (G : Type v) (U : Type w) (Ω : Type u) [AddCommGroup G] where
  /-- The random, secret key — the "pad". -/
  pad : Ω → G
  /-- The message source. -/
  source : Ω → U
  /-- The encoding transformation `σ : U → G`. -/
  encode : U → G
  /-- The encoding is invertible. -/
  encode_injective : Function.Injective encode

/-- The ciphertext `Y = W + σ ∘ Z` of the one-time pad. -/
def Encryption.cipher (e : Encryption G U Ω) : Ω → G :=
  fun ω ↦ e.pad ω + e.encode (e.source ω)

/-- Decryption of a ciphertext value `y`, for the pad value `w`, using an explicit decoding
function `decode : G → U` inverse to `σ`; source decryption is `σ⁻¹ (y - W ω)`. -/
def Encryption.decrypt (e : Encryption G U Ω) (decode : G → U) (y : G) (ω : Ω) : U :=
  decode (y - e.pad ω)

/-- Correctness of decryption: if `decode` inverts `σ`, then decrypting
`Y ω = W ω + σ (Z ω)` with pad `W ω` recovers the message `Z ω`. -/
theorem Encryption.decrypt_cipher (e : Encryption G U Ω) (decode : G → U)
    (h : ∀ u, decode (e.encode u) = u) (ω : Ω) :
    e.decrypt decode (e.cipher ω) ω = e.source ω := sorry

/-- The ciphertext `Y = W + σ ∘ Z` is uniformly distributed over the finite group `G` when the pad
`W` is uniform and independent of the message source `Z` (Theorem 8.3.10 (1)). -/
theorem uniformCipher [Fintype G] [Nonempty G] (e : Encryption G U Ω) {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSingletonClass G]
    (hpad : HasLaw e.pad (PMF.uniformOfFintype G).toMeasure μ)
    (hindep : IndepFun e.pad e.source μ) (hSource : AEMeasurable e.source μ) :
    HasLaw e.cipher (PMF.uniformOfFintype G).toMeasure μ := sorry

/-- One-time-pad security: if the pad `W` is uniformly distributed over the finite group `G` and
independent of the message source `Z`, then the ciphertext `Y = W + σ ∘ Z` is independent of `Z`,
so for any ciphertext value `t` the conditional law of `Z` given `Y = t` is the law of `Z`. -/
theorem cipher_indep_source [Fintype G] [Nonempty G] (e : Encryption G U Ω) {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSingletonClass G]
    (hpad : HasLaw e.pad (PMF.uniformOfFintype G).toMeasure μ)
    (hindep : IndepFun e.pad e.source μ) (hSource : AEMeasurable e.source μ) :
    IndepFun e.cipher e.source μ := sorry

/-- Pad reuse: for two message sources `Z`, `Z'` encrypted with the same pad `W` and the same
encoding `σ`, the difference of the ciphertexts `Y = W + σ Z` and `Y' = W + σ Z'` is
`Y - Y' = σ Z - σ Z'`; the difference of ciphertexts reveals the difference of encoded messages,
so `(Z, Z')` and `(Y, Y')` are in general not independent. -/
theorem padReuse_difference (W : Ω → G) (Z : Ω → U) (Z' : Ω → U) (σ : U → G) (ω : Ω) :
    (W ω + σ (Z ω)) - (W ω + σ (Z' ω)) = σ (Z ω) - σ (Z' ω) := sorry

/-- The source's concrete two-message example: with `Z = Fin 1000` and `Z' = Fin 2`, both
encrypted with the same pad under the encoding `σ = Fin.val` into `ZMod 1000`, a common pad value
`w` together with the ciphertext observations `w + u = t` and `w + u' = t'` forces the first
message to satisfy `σ u = t - t' + σ u'`. -/
theorem example_cipher_fiber (u : Fin 1000) (u' : Fin 2) (t t' : ZMod 1000) {w : ZMod 1000}
    (ht : w + (u.val : ZMod 1000) = t) (ht' : w + (u'.val : ZMod 1000) = t') :
    (u.val : ZMod 1000) = t - t' + (u'.val : ZMod 1000) := sorry

/-- The messages compatible with the ciphertext pair `(t, t')` under pad reuse: for the two
distinct second-source messages `u₁' ≠ u₂'` of `Fin 2`, the compatible encoded first messages are
exactly `t - t' + σ u₁'` and `t - t' + σ u₂'` (`σ = Fin.val`), so the adversary's posterior on `Z`
is supported on two messages. -/
theorem example_cipher_compatibleFiber (u1' u2' : Fin 2) (h12 : u1' ≠ u2') (t t' : ZMod 1000) :
    (Finset.univ.image (fun u : Fin 2 ↦ t - t' + (u.val : ZMod 1000))) =
      ({t - t' + (u1'.val : ZMod 1000), t - t' + (u2'.val : ZMod 1000)} :
        Finset (ZMod 1000)) := sorry

end OneTimePad

end ProbabilityTheory

end
