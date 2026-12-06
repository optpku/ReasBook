/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Remark 4.8.3 (source §4.6.2, "Chinese remaindering with errors"): redundancy is necessary, and
CRT on the *known* good positions would already decode

Source passage (Shoup, §4.6.2):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 114.







This label is a *qualitative* remark, so its independent mathematical clauses are recorded as
atomic declarations rather than one conjunction or existential package:

* (1) `redundancy_bound_is_sharp` — the source's first sentence: with the message only bounded by
  `0 ≤ a ≤ M`, no bound `M` at least the modulus `n` leaves any room for redundancy, so "somewhat
  smaller than `n`" is forced; concretely, if `n ≤ M` then the residue `a mod n` loses the
  information needed to single out `a` from its CRT residue, i.e. both `a` and `a - n` share the
  full residue tuple `(a mod n i)`. This is the precise sense in which the bound must be strictly
  below `n`.
* (2) `crtOnGoodPositions_decode` — the source's hypothetical: if the set `B` of bad positions is
  *known*, and the product `∏ i ∈ G, n i` over the good positions `G = Bᶜ` exceeds the message
  bound `M`, then the Chinese remainder theorem applied to the received residues at the good
  positions reconstructs `a` exactly (`decodeOn G = a`), independently of what happened at `B`.

* (3) `goodPositionDecoder_needs_correctSet` — the source's closing sentence ("Bob will not know a
priori the locations of the bad positions, and so this approach will not work"): the good-position
decoder of (2) consumes the genuine good set `G`, and feeding it a wrong set of positions can return
the wrong message. A concrete two-modulus witness records that failure.

Nothing here asserts the decoding guarantee of the actual algorithm from `(b i)` and the combined
`b` without knowing `B`; that is the surrounding Theorem 4.9 / Algorithm 4.8.1 content.
-/

public section

open scoped BigOperators

namespace CRTWithErrorsRemark

universe u

/-- The §4.6.2 setup reused by Remark 4.8.3: a finite family of pairwise coprime moduli `n i`, the
product modulus `n = ∏ i, n i`, and the message bound `M` of the source's `0 ≤ a ≤ M`. The "good"
and "bad" position sets `G`, `B` partition the coordinate set, matching the source's
`G = {i | a i = b i}` and `B = {i | a i ≠ b i}`. -/
structure Setup (ι : Type u) where
  /-- The pairwise relatively prime moduli `n i` of the source's family `{n i}`. -/
  n : ι → ℕ
  /-- The source's hypothesis that each modulus is positive. -/
  n_pos : ∀ i, 0 < n i
  /-- The source's hypothesis that the moduli are relatively prime in pairs. -/
  n_coprime : Pairwise (fun i j ↦ (n i).Coprime (n j))
  /-- The bound `M` of the source's requirement `0 ≤ a ≤ M`. -/
  M : ℕ

/-- The structure floor: an explicit constructor for a `Setup` from the source's concrete data (a
positive pairwise coprime modulus family and the message bound `M`). It returns a genuine `Setup`
with no proof obligations left implicit, so downstream items can build instances from data. -/
def mkSetup (n : ι → ℕ) (n_pos : ∀ i, 0 < n i)
    (n_coprime : Pairwise (fun i j ↦ (n i).Coprime (n j))) (M : ℕ) : Setup ι :=
  ⟨n, n_pos, n_coprime, M⟩

/-- The product modulus `n = ∏ i, n i` of the source's family. -/
def Setup.product (S : Setup ι) [Fintype ι] : ℕ :=
  ∏ i, S.n i

/-- The product `∏ i ∈ G, n i` of the moduli at the good positions, the quantity the source compares
against `M`. -/
def Setup.goodProduct (S : Setup ι) (G : Finset ι) : ℕ :=
  ∏ i ∈ G, S.n i

/-- The Chinese remainder reconstruction from the *good* positions: the source's "applying the
Chinese remainder theorem to the `a i`'s and `n i`'s at the good positions". Given the received
residues `b` and the known good set `G`, this is `chinRem (b i) mod n i` over `i ∈ G`, a concrete
natural number in `[0, ∏ i ∈ G, n i)`. -/
noncomputable def Setup.decodeOn (S : Setup ι) (G : Finset ι) (b : ι → ℤ) : ℕ :=
  Nat.chineseRemainderOfFinset (fun i ↦ (b i).toNat) S.n G
    (fun i _ ↦ (S.n_pos i).ne')
    (fun _ _ _ _ hij ↦ S.n_coprime hij)

/-- Remark 4.8.3 (1): the source's redundancy requirement is forced. If the message bound `M` is at
least the modulus `n`, then the CRT encoding `a ↦ (a mod n i)` is not injective on the admissible
range `[0, M]`: the two distinct admissible messages `a` and `a - n` (both in `[0, M]` when
`n ≤ a ≤ M`) produce *identical* residues `a - n ≡ a (mod n i)` at every position, so no decoder can
tell them apart from the encoding. This is the exact sense in which `M` must be "somewhat smaller
than `n`". -/
theorem redundancy_bound_is_sharp (S : Setup ι) [Fintype ι] {a : ℤ}
    (ha_le : a ≤ S.M) (hMn : (S.product : ℤ) ≤ S.M) (hn_le : (S.product : ℤ) ≤ a) :
    (∀ i, (a - S.product) % (S.n i : ℤ) = a % (S.n i : ℤ)) ∧
      (a - S.product ≠ a) ∧
      (0 ≤ a - S.product ∧ a - S.product ≤ S.M) := sorry

/-- Remark 4.8.3 (2): the source's conditional recovery. Suppose the bad positions are contained in the
*known* set `B` (so `G = Bᶜ` are good positions where `b i = a mod n i`), the message satisfies
`0 ≤ a ≤ M`, and the product of the good moduli exceeds the message bound `M`. Then CRT applied to
the good positions reconstructs `a` exactly: `S.decodeOn G b = a.toNat`. The positivity/`<` range
hypotheses ensure the reconstructed integer is the source's `a` and not merely congruent to it. -/
theorem crtOnGoodPositions_decode (S : Setup ι) [Fintype ι] {a : ℤ} {b : ι → ℤ}
    {B G : Finset ι} (hcompl : ∀ i, i ∈ B ↔ i ∉ G)
    (ha_nonneg : 0 ≤ a) (ha_le : a ≤ S.M)
    (hgood : ∀ i ∈ G, b i = a % (S.n i : ℤ))
    (hM : (S.M : ℤ) < (S.goodProduct G : ℤ)) :
    (S.decodeOn G b : ℤ) = a := sorry

/-- Remark 4.8.3 (3): the source's closing observation that the good-position approach "will not work"
when the bad positions are unknown. The conditional recovery `crtOnGoodPositions_decode` requires
`G` to be the *genuine* good set (its `hgood` hypothesis); if Bob feeds the decoder a wrong set of
positions, the reconstruction can be wrong. This clause records a concrete witness of that failure:
for the two-modulus setup `n 0 = 2`, `n 1 = 3` and message `a = 4`, the received tuple `b = (0, 2)`
agrees with `a` only at coordinate `0`, and decoding at the *wrong* singleton `{1}` returns `2 ≠ 4`,
so the good-position method genuinely needs the correct `G`. -/
theorem goodPositionDecoder_needs_correctSet :
    ∃ (S : Setup (Fin 2)) (a : ℤ) (b : Fin 2 → ℤ) (G : Finset (Fin 2)),
      S.n 0 = 2 ∧ S.n 1 = 3 ∧ a = 4 ∧ b 0 = 0 ∧ b 1 = 2 ∧
        (G = {1}) ∧ (S.decodeOn G b : ℤ) ≠ a := sorry

end CRTWithErrorsRemark

-- Canonical anchors underlying the source's setup but not restated by the remark: the indexed
-- Chinese remainder map on the good positions, its `< ∏ i ∈ G, n i` range, and the `ZMOD` congruence
-- surface used to relate received residues to messages.
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check Int.ModEq
#check Int.mod_modEq
