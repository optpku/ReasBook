/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_10_2
public import Mathlib.Data.ZMod.Basic

/-!
# Multiplicative malleability of RSA encryption

Source (Shoup, §4.7 "The RSA cryptosystem", Exercise 4.25 / book Exercise 4.10.2): Alice encrypts
her bid `m` by the RSA rule `β := [m ^ e]_n`. The reusable mathematical core behind the exercise's
attack is that the RSA ciphertext map `Nat.rsaEncrypt e : ZMod N → ZMod N`, `α ↦ α ^ e`, is
*multiplicative*: it is an endomorphism of the residue ring `ZMod N` with respect to `*`.

Because `(a * b) ^ e = a ^ e * b ^ e` in any commutative ring, an eavesdropper who knows the public
ciphertext `β = rsaEncrypt e m` of a message `m` can multiply it by the *public* value
`rsaEncrypt e c = c ^ e` to obtain a valid ciphertext of a related plaintext — multiplicative
malleability. This module owns the source-independent primitives `Nat.rsaEncrypt_mul` and its raw
power companion `Nat.rsaEncrypt_mul_apply`; the exercise's `10%` inflation attack is stated in the
source-facing target.

Statements only: every proof body is `:= sorry`.
-/

public section

namespace Nat

/-- Multiplicativity of the RSA ciphertext map: encrypting a product `a * b` is the product of the
encryptions, `rsaEncrypt e (a * b) = rsaEncrypt e a * rsaEncrypt e b`. This is the formal
multiplicative malleability of the RSA ciphertext map `α ↦ α ^ e`, the endomorphism property of
`Nat.rsaEncrypt e` with respect to the ring multiplication of `ZMod N`. -/
theorem rsaEncrypt_mul {N : ℕ} (e : ℕ) (a b : ZMod N) :
    rsaEncrypt e (a * b) = rsaEncrypt e a * rsaEncrypt e b :=
  sorry

/-- Raw-power companion for `Nat.rsaEncrypt_mul`: exposing the ciphertext map as `α ↦ α ^ e`, the
multiplicativity law reads `(a * b) ^ e = a ^ e * b ^ e`. This is the `mul_pow` form of the
multiplicativity owner, useful for rewriting without unfolding `Nat.rsaEncrypt`. -/
theorem rsaEncrypt_mul_apply {N : ℕ} (e : ℕ) (a b : ZMod N) :
    rsaEncrypt e (a * b) = a ^ e * b ^ e :=
  sorry

end Nat
