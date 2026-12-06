/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# `ResidueEncoding`: the Chinese remainder encoding `a ↦ (a mod n i)` of Shoup Remark 4.8.1

Shoup §4.6.2 opens with the interpretation of the Chinese remainder theorem as an *encoding*: an
integer `a` with `0 ≤ a < n`, where `n = n 1 ⋯ n k` and the family `{n i}` is pairwise relatively
prime, is encoded as the residue sequence `(a 1, …, a k)` with `a i = a mod n i`, and `a` can be
recovered from that encoding.

## Translation

The reusable owner is the source's *encoding map* made into a first-class object:
`CRTWithErrors.ResidueEncoding` bundles the pairwise-coprime modulus family `n i` together with its
pairwise-coprimality witness and the canonical ring equivalence
`ZMod (∏ i, n i) ≃+* Π i, ZMod (n i)` supplied by mathlib's `ZMod.prodEquivPi`. The source's
encoding `a ↦ (a mod n i)` is `ResidueEncoding.encode`, its componentwise reading is
`ResidueEncoding.encode_apply`, and the recovery of `a` in `[0, n)` is the round-trip pair
`ResidueEncoding.decode_encode` / `ResidueEncoding.encode_decode`.

This is the item-owned foundation module: it owns the primitive encoding data and its companion API
and is imported directly by `Ch4.Remark_4_8_1` and by later §4.6.2 items. The structure stores no
`sorry` and no hidden choices: its `equiv` field is literally `ZMod.prodEquivPi n n_coprime`.
Statements only; every `Prop`-valued theorem body is `:= sorry`.
-/

public section

open scoped BigOperators

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι]

/-- Remark 4.8.1 (data owner): the Chinese remainder *encoding* of a pairwise-coprime modulus
family. The source's `{n i}_{i = 1}^{k}` is the family `n` and its "pairwise relatively prime" is
`n_coprime`, and the source's encoding `a ↦ (a mod n 1, …, a mod n k)` is the bundled ring
equivalence `equiv : ZMod (∏ i, n i) ≃+* Π i, ZMod (n i)`, which is mathlib's `ZMod.prodEquivPi`.
Bundling makes the encoding a nameable, transportable `Type`-valued object so later §4.6.2 items can
compose and decode it, instead of restating the CRT content. -/
structure ResidueEncoding (ι : Type u) [Fintype ι] where
  /-- The pairwise relatively prime moduli `n 1, …, n k` of the source's family `{n i}`. -/
  n : ι → ℕ
  /-- The source's hypothesis that each modulus is positive. -/
  n_pos : ∀ i, 0 < n i
  /-- The source's hypothesis that the moduli are relatively prime in pairs. -/
  n_coprime : Pairwise (fun i j ↦ (n i).Coprime (n j))
  /-- The source's encoding `a ↦ (a mod n 1, …, a mod n k)` as a ring equivalence
  `ZMod (∏ i, n i) ≃+* Π i, ZMod (n i)`; canonically `ZMod.prodEquivPi n n_coprime`. -/
  equiv : ZMod (∏ i, n i) ≃+* (Π i, ZMod (n i))

/-- The structure floor: build the `ResidueEncoding` owner from the source's concrete data alone (a
positive pairwise-coprime modulus family). The `equiv` field is set to the canonical
`ZMod.prodEquivPi n n_coprime`, so the constructor is `sorry`-free and carries no hidden choice. -/
noncomputable def ResidueEncoding.ofModuli (n : ι → ℕ) (n_pos : ∀ i, 0 < n i)
    (n_coprime : Pairwise (fun i j ↦ (n i).Coprime (n j))) : ResidueEncoding ι where
  n := n
  n_pos := n_pos
  n_coprime := n_coprime
  equiv := ZMod.prodEquivPi n n_coprime

namespace ResidueEncoding

/-- Remark 4.8.1: the source's encoding map `a ↦ (a mod n 1, …, a mod n k)`, as a named term. An
integer `a` is read in the residue ring `ZMod (∏ i, E.n i)` and sent to its residue tuple through
the bundled equivalence `E.equiv`. -/
def encode (E : ResidueEncoding ι) (a : ℕ) : Π i, ZMod (E.n i) :=
  E.equiv (a : ZMod (∏ i, E.n i))

/-- Remark 4.8.1 (componentwise reading): the `i`-th component of the encoding is `a` reduced modulo
`n i`, i.e. the source's `a i = a mod n i`. The reduction is mathlib's `ZMod.castHom` along the
divisibility `n i ∣ ∏ j, n j`. -/
theorem encode_apply (E : ResidueEncoding ι) (a : ℕ) (i : ι) :
    E.encode a i
      = ZMod.castHom (Finset.dvd_prod_of_mem E.n (Finset.mem_univ i)) (ZMod (E.n i))
          (a : ZMod (∏ j, E.n j)) :=
  sorry

/-- Remark 4.8.1 (1): the encoding is injective. Distinct residues in `ZMod (∏ i, E.n i)` — in
particular distinct integers `a`, `a'` with `0 ≤ a, a' < ∏ i, E.n i` — have distinct residue tuples,
so `a` is uniquely determined by its encoding. This is the mathematical content of "we can recover
`a` from this encoding". -/
theorem encode_injective (E : ResidueEncoding ι) :
    Set.InjOn E.encode {a : ℕ | a < ∏ i, E.n i} :=
  sorry

/-- Remark 4.8.1 (2): recoverability. For every integer `a` in the source's range `0 ≤ a < n`, there
is exactly one integer `b` in the same range carrying the full residue tuple of `a`, i.e. satisfying
`b ≡ a [MOD n i]` for all `i`. This is the source's "we can … recover `a` from this encoding"
stated as the unique-residue clause. -/
theorem existsUnique_residue (E : ResidueEncoding ι) (a : ℕ) (ha : a < ∏ i, E.n i) :
    ∃! b : ℕ, b < ∏ i, E.n i ∧ ∀ i, b ≡ a [MOD E.n i] :=
  sorry

/-- The representative in `[0, ∏ i, E.n i)` of the residue class of `a`: the canonical `ZMod` view
of the source's recovered integer `b` (Algorithm 4.8.1 step 1's `0 ≤ b < n`). It stays on the
canonical
`ZMod` carrier rather than on the `Nat.chineseRemainderOfFinset` subtype. -/
def crtResidue (E : ResidueEncoding ι) (a : ℕ) : ℕ :=
  (a : ZMod (∏ i, E.n i)).val

/-- Remark 4.8.1: the recovery map `(a mod n 1, …, a mod n k) ↦ a`. A residue tuple is sent back to
the representative in `[0, ∏ i, E.n i)` of its residue class through the inverse equivalence
`E.equiv.symm`, so that decoding an encoding returns the source's `a`. -/
def decode (E : ResidueEncoding ι) (x : Π i, ZMod (E.n i)) : ℕ :=
  (E.equiv.symm x).val

/-- Remark 4.8.1: decoding an encoding recovers the message. For `a` in the source's range
`0 ≤ a < n`, `E.decode (E.encode a) = a`, which is exactly the source's "we can … recover `a` from
this encoding". -/
theorem decode_encode (E : ResidueEncoding ι) (a : ℕ) (ha : a < ∏ i, E.n i) :
    E.decode (E.encode a) = a :=
  sorry

/-- Remark 4.8.1: the other round trip. Encoding a decoded residue tuple returns that tuple, so
`encode` and `decode` are mutually inverse and the encoding is a bijection onto the residue tuples;
this is the set-theoretic content of the ring equivalence `E.equiv`. -/
theorem encode_decode (E : ResidueEncoding ι) (x : Π i, ZMod (E.n i)) :
    E.encode (E.decode x) = x :=
  sorry

end ResidueEncoding

/-- Bridge to the project's existing CRT representative surface: the recovered representative
`E.crtResidue a` agrees with the canonical mathlib subtype owner `Nat.chineseRemainderOfFinset`
applied to the residues `a % E.n i` over the full coordinate set, so the `ZMod` view here and the
subtype view used by `Ch4.Remark_4_8_3` and `Ch4.Exercise_4_10_3` coincide. -/
theorem crtResidue_eq_chineseRemainderOfFinset (E : ResidueEncoding ι) (a : ℕ) :
    E.crtResidue a
      = (Nat.chineseRemainderOfFinset (fun i ↦ a % E.n i) E.n Finset.univ
          (fun i _ ↦ (E.n_pos i).ne')
          (fun i _ j _ hij ↦ E.n_coprime hij)).val :=
  sorry

end CRTWithErrors
