/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

/-!
# Public-key cryptosystems

A public-key cryptosystem consists of a message type, a ciphertext type, a type of public keys, a
type of private keys, an encryption map depending on a public key, a decryption map depending on a
private key, and the requirement that decryption with a private key recovers a message encrypted
with the corresponding public key. The public key may be published, while the private key is kept
secret.
-/

public section

namespace ReasLib.Cryptography.PublicKey

/-- A public-key cryptosystem: messages are encrypted with a public key and decrypted with a
corresponding private key, and decryption recovers the original message. -/
structure PublicKeyScheme where
  /-- The type of plaintext messages. -/
  Message : Type
  /-- The type of ciphertexts transmitted over the insecure channel. -/
  Ciphertext : Type
  /-- The type of public encryption keys. -/
  PublicKey : Type
  /-- The type of secret decryption keys. -/
  PrivateKey : Type
  /-- Encryption of a message under a public key. -/
  encrypt : PublicKey → Message → Ciphertext
  /-- Decryption of a ciphertext under a private key. -/
  decrypt : PrivateKey → Ciphertext → Message
  /-- Decrypting with the private key corresponding to a public key recovers the original
  message. -/
  decrypt_encrypt : ∀ (pk : PublicKey) (sk : PrivateKey) (m : Message),
    decrypt sk (encrypt pk m) = m

variable {Message Ciphertext PublicKey PrivateKey : Type}

/-- The public-key cryptosystem determined by message, ciphertext, public-key, and private-key
types, encryption and decryption maps, and the decryption-correctness law. -/
def publicKeyScheme {Message Ciphertext PublicKey PrivateKey : Type}
    (encrypt : PublicKey → Message → Ciphertext)
    (decrypt : PrivateKey → Ciphertext → Message)
    (decrypt_encrypt : ∀ (pk : PublicKey) (sk : PrivateKey) (m : Message),
      decrypt sk (encrypt pk m) = m) : PublicKeyScheme where
  Message := Message
  Ciphertext := Ciphertext
  PublicKey := PublicKey
  PrivateKey := PrivateKey
  encrypt := encrypt
  decrypt := decrypt
  decrypt_encrypt := decrypt_encrypt

/-- A public-key cryptosystem stores the law that decrypting an encrypted message with the
corresponding private key returns the original message. -/
theorem publicKeyScheme_decrypt_encrypt (S : PublicKeyScheme) (pk : S.PublicKey)
    (sk : S.PrivateKey) (m : S.Message) :
    S.decrypt sk (S.encrypt pk m) = m := sorry

end ReasLib.Cryptography.PublicKey
