/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Cryptography.PublicKey

/-!
# Example 4.10.1: RSA as a public-key cryptosystem

Source (Shoup, §4.7 "The RSA cryptosystem", opening example): Alice wants to send a secret message
to Bob over an insecure network on which an adversary may eavesdrop, so sending the message "in the
clear" is not an option. Older, more traditional techniques would require Alice and Bob to share a
secret key between them, which creates the problem of securely generating that shared secret. The
RSA cryptosystem is an example of a public-key cryptosystem: Bob publishes a "public key" while
keeping a corresponding "private key" secret; Alice obtains Bob's public key and uses it to encrypt
her message, and upon receipt Bob uses his private key to decrypt it, obtaining the original
message.

The reusable interface for this vocabulary is
`ReasLib.Cryptography.PublicKey.PublicKeyScheme`, which stores the message, ciphertext,
public-key, and private-key types together with encryption, decryption, and the requirement that
decryption recovers the message. RSA is one instance of this interface.
-/

/- Example 4.10.1: a public-key cryptosystem is a scheme with explicit message, ciphertext,
public-key, and private-key types, encryption using the public key, decryption using the private
key, and the law that decryption undoes encryption. -/
public section

namespace Ch4

universe u v w x

/-- Public encryption and private decryption work together for matching keys. -/
structure SourcePublicKeyScheme (Message : Type u) (Ciphertext : Type v)
    (PublicKey : Type w) (PrivateKey : Type x) where
  matched : PublicKey → PrivateKey → Prop
  encrypt : PublicKey → Message → Ciphertext
  decrypt : PrivateKey → Ciphertext → Message
  recover : ∀ publicKey privateKey, matched publicKey privateKey →
    ∀ message, decrypt privateKey (encrypt publicKey message) = message

end Ch4
