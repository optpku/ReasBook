/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_5_ConditionalDistribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_10_OneTimePad

/-!
# Example 8.3.10: the one-time pad encryption scheme

Source Example 8.25. A random, secret key `W : Ω → G` (the "pad"), uniformly distributed over a
finite additive group `G`, is shared by Alice and Bob. A message source `Z : Ω → U` draws messages
from a finite value set `U`, `σ : U → G` is an invertible encoding transformation, and the
ciphertext is `Y := W + σ ∘ Z`. Decryption is `Z = σ⁻¹ (Y - W)`; security is that `Y` is
independent of `Z`, so the conditional distribution of `Z` given `Y = t` is the distribution of
`Z` (Theorem 8.3.10). Reusing the pad for a second, independent source `Z'` with ciphertext
`Y' := W + σ ∘ Z'` breaks this: `Y - Y' = σ Z - σ Z'`, so `(Z, Z')` and `(Y, Y')` are in general
not independent, and an eavesdropper seeing both texts learns `σ Z - σ Z'` up to a fixed shift.

The single-message encryption/decryption data and the security statements are owned by the
directly importable module `Ch8/Example_8_3_10_OneTimePad.lean`, which records the ciphertext law,
the independence of ciphertext and message, the decryption identity, the pad-reuse correlation
`Y - Y' = σ Z - σ Z'`, and the concrete 1000-message / 2-message compatible-message set.
Bit-string pads with bitwise exclusive-or are the `Fin 2 → Bool` instance of the same
finite-group construction.

The first labeled entry below states the labelled textbook claim that reuse breaks security: the
ciphertext difference reveals the encoded message difference. The second entry checks the
single-use security statement.
-/

open MeasureTheory ProbabilityTheory

universe u v w

@[expose] public section

namespace ProbabilityTheory

variable {G : Type v} [AddCommGroup G] [MeasurableSpace G]
variable {U : Type w} [MeasurableSpace U] [DiscreteMeasurableSpace U]
variable {Ω : Type u} [MeasurableSpace Ω]

/--
Example 8.3.10: pad reuse breaks one-time-pad security. If a shared uniform pad `W` is used to
encrypt both `Z` and a second source `Z'` under the same encoding `σ`, with ciphertexts
`Y = W + σ Z` and `Y' = W + σ Z'`, then `Y - Y' = σ Z - σ Z'`: an eavesdropper who sees both
ciphertexts learns the difference of the encoded messages, so in general `(Z, Z')` and `(Y, Y')`
are not independent. The concrete case is recorded as
`OneTimePad.example_cipher_compatibleFiber`: with `Z` on 1000 messages and `Z'` uniform on two
distinct messages `u₁' ≠ u₂'`, the observed ciphertexts constrain `σ Z` to the two values
`t - t' + σ uᵢ'`, leaving only a 1-in-2 ambiguity.
-/
theorem oneTimePad_padReuse_leaks (W : Ω → G) (Z Z' : Ω → U) (σ : U → G) (ω : Ω) :
    (W ω + σ (Z ω)) - (W ω + σ (Z' ω)) = σ (Z ω) - σ (Z' ω) := sorry

/-
Example 8.3.10 (one-time-pad security): with `Y := W + σ ∘ Z`, `Y` is independent of `Z`, so
observing the ciphertext `t = Y ω` leaves the conditional distribution of `Z` unchanged. The
security statement itself is owned by `OneTimePad.cipher_indep_source`.
-/


/-- The distribution of a single message is unchanged after observing its ciphertext. -/
theorem oneTimePad_message_conditional_mass [Fintype G] [MeasurableSingletonClass G] [Fintype U]
    (e : OneTimePad.Encryption G U Ω) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpad : HasLaw e.pad (PMF.uniformOfFintype G).toMeasure μ)
    (hindep : IndepFun e.pad e.source μ) (hSource : AEMeasurable e.source μ) (t : G) (u : U) :
    μ[rvEvent e.source u | rvEvent e.cipher t] = μ (rvEvent e.source u) := by sorry

end ProbabilityTheory

public section
/-- Single-use perfect secrecy with a uniform independent pad. -/
alias ProbabilityTheory.OneTimePad.perfect_secrecy_8_3_10 :=
  ProbabilityTheory.OneTimePad.cipher_indep_source
/-- The decryption computation recovers the message when decoding reverses encoding. -/
alias ProbabilityTheory.OneTimePad.recovery_8_3_10 :=
  ProbabilityTheory.OneTimePad.Encryption.decrypt_cipher
/-- Reused pads restrict the first encoded message to the two-message compatibility fiber. -/
alias ProbabilityTheory.OneTimePad.two_candidate_fiber_8_3_10 :=
  ProbabilityTheory.OneTimePad.example_cipher_compatibleFiber

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable
/-- The source numerical pad-reuse example really leaves probability1/2 on each of two messages. -/
theorem reused_pad_two_message_posterior (a b : ZMod 1000) (hab : a ≠ b)
    (y y' c : ZMod 1000) :
    let μ := (PMF.uniformOfFintype (ZMod 1000 × ZMod 1000 × Fin 2)).toMeasure
    let observed := {o : ZMod 1000 × ZMod 1000 × Fin 2 |
      o.1 + o.2.1 = y ∧ o.1 + (if o.2.2.val = 0 then a else b) = y'}
    μ.real ({o | o.2.1 = c} ∩ observed) / μ.real observed =
      if c = y - y' + a ∨ c = y - y' + b then 1 / 2 else 0 := by sorry
end AntStatements.Ch8
