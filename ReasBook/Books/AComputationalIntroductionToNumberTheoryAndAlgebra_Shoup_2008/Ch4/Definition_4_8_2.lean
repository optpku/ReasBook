/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Definition 4.8.2 (source §4.6.2, "Chinese remaindering with errors"): the product bound `P`

Shoup §4.6.2 fixes pairwise-coprime moduli `n 1, …, n k` and a specified error bound `ℓ`
(Assumption 4.8.1, `|B| ≤ ℓ`), and then introduces a numeric parameter `P`:

> Let `P` be an upper bound on the product of any `ℓ` of the integers `n 1, …, n k`
> (e.g., we could take `P` to be the product of the `ℓ` largest numbers among `n 1, …, n k`).

`P` is used downstream as the threshold `t∗ := P` of Algorithm 4.8.1 and in the standing
hypothesis `n > 2 M P ^ 2` of the decoding theorem.

## Translation

The source introduces no new carrier or algebraic structure: it only constrains a specified
`ℕ` parameter by a universal product bound over the subfamilies of at most `ℓ` moduli. The
faithful formal owner is therefore a `Prop`-valued predicate on the (unbundled) modulus family
`n : ι → ℕ`, reading "any `ℓ` of the `n i`" as an arbitrary `Finset ι` of cardinality at most `ℓ`
and the source's product as `∏ i ∈ s, n i`. This convention stays faithful for `ℓ` larger than the
number of moduli, where it asks for the product of all of them. `ℓ` and `P` stay explicit parameters because they are
specified, noncanonical numeric choices, not a coherent interface selected by instance search.
This mirrors the local bound-predicate precedent `GoodBadPositions.IsWithinBadBound`
(Assumption 4.8.1). Companions expose the verbatim inequality (`IsProductBound_iff`), the
boundary specializations (`zero`, `univ`, `mono`), and the source's parenthetical example through
the concrete largest-`ℓ`-subset product `maxCardProduct` and the data-carrying witness
`ClearsProductBound`. Statements only; every proof body is `:= sorry`.
-/

public section

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι]

/-- Definition 4.8.2: `P` is an upper bound on the product of any `ℓ` of the moduli `n 1, …, n k`,
that is, `∏ i ∈ s, n i ≤ P` for every `s : Finset ι` with `s.card ≤ ℓ` (at most `ℓ` moduli). The
parameters `ℓ` and `P` are explicit because they are specified, noncanonical numeric choices. -/
def IsProductBound (n : ι → ℕ) (ℓ P : ℕ) : Prop :=
  ∀ s : Finset ι, s.card ≤ ℓ → ∏ i ∈ s, n i ≤ P

/-- Companion spec for the product bound: the predicate `IsProductBound n ℓ P` unfolds to the
source's verbatim statement that the product over every subfamily of at most `ℓ` moduli is at
most `P`. -/
theorem IsProductBound_iff (n : ι → ℕ) (ℓ P : ℕ) :
    IsProductBound n ℓ P ↔ ∀ s : Finset ι, s.card ≤ ℓ → ∏ i ∈ s, n i ≤ P :=
  sorry

/-- Boundary case `ℓ = 0` of the product bound: the only subfamily of at most `0` moduli is the
empty set and its product is `1`, so the bound holds exactly when `1 ≤ P`. -/
theorem IsProductBound.zero (n : ι → ℕ) (P : ℕ) :
    IsProductBound n 0 P ↔ 1 ≤ P :=
  sorry

/-- Whole-family use of the product bound: any bound on the products of subfamilies of at most `ℓ`
moduli also bounds the full modulus product `∏ i, n i` used downstream, since the whole index set is
a subfamily of cardinality `Fintype.card ι`, and if `ℓ ≤ Fintype.card ι` it has at most `ℓ`
elements. -/
theorem IsProductBound.univ (n : ι → ℕ) (ℓ P : ℕ) (h : IsProductBound n ℓ P)
    (hℓ : Fintype.card ι ≤ ℓ) :
    (∏ i, n i) ≤ P :=
  sorry

/-- Monotonicity of the product bound in the numerical bound `P`: a larger `P` still bounds the
product over every subfamily of at most `ℓ` moduli. Used to weaken or transport the hypothesis
`IsProductBound n ℓ P`. -/
theorem IsProductBound.mono (n : ι → ℕ) (ℓ : ℕ) {P P' : ℕ} :
    IsProductBound n ℓ P → P ≤ P' → IsProductBound n ℓ P' :=
  sorry

/-- Source use of the product bound: a family `s` of at most `ℓ` moduli together with a proof
`s.card ≤ ℓ` yields the product inequality `∏ i ∈ s, n i ≤ P` directly, recovering the shape
`(∏ i ∈ B, n i) ≤ P` consumed by Algorithm 4.8.1. -/
theorem IsProductBound.prod_le (n : ι → ℕ) (ℓ P : ℕ) (h : IsProductBound n ℓ P)
    (s : Finset ι) (hs : s.card ≤ ℓ) :
    (∏ i ∈ s, n i) ≤ P :=
  sorry

/-- The product of the `ℓ` largest moduli among `n 1, …, n k`: the maximum of `∏ i ∈ s, n i` over
all `s : Finset ι` with `s.card ≤ ℓ`. Taking `P` to be this value realizes the parenthetical
`(e.g., …)` of the source, where `P` is the product of the `ℓ` largest numbers among `n 1, …, n k`.
Since every subfamily of at most `ℓ` moduli has at most `min ℓ k` elements and nonnegative product,
the maximum is attained at a subfamily of exactly `min ℓ k` elements, so the value is correct also for
`ℓ = 0` (giving `1`) and for `ℓ` exceeding the number of moduli. The value is concrete: it is the
`Finset.sup` of the products over the subfamilies with `card ≤ ℓ`. -/
def maxCardProduct (n : ι → ℕ) (ℓ : ℕ) : ℕ :=
  ((Finset.univ : Finset ι).powerset.filter fun s ↦ s.card ≤ ℓ).sup fun s ↦
    ∏ i ∈ s, n i

/-- The concrete largest-`ℓ`-subset product is itself an upper bound on the product of any at most
`ℓ` of the moduli, i.e. the product of the `ℓ` largest numbers among `n 1, …, n k` gives a concrete
`IsProductBound` witness. -/
theorem isProductBound_maxCardProduct (n : ι → ℕ) (ℓ : ℕ) :
    IsProductBound n ℓ (maxCardProduct n ℓ) :=
  sorry

/-- Dominating form of the largest-`ℓ`-subset product: any `P` at least `maxCardProduct n ℓ` is an
upper bound on the product of any at most `ℓ` of the moduli, producing a canonical `IsProductBound` witness
from a concrete dominating value. -/
theorem IsProductBound.of_maxCardProduct_le (n : ι → ℕ) (ℓ P : ℕ) :
    maxCardProduct n ℓ ≤ P → IsProductBound n ℓ P :=
  sorry

/-- Uniform-bound specialization: if all moduli are at most a common `b`, then the product of any
at most `ℓ` of them is at most `b ^ ℓ`, giving the concrete `IsProductBound` witness
`IsProductBound n ℓ (b ^ ℓ)`. -/
theorem IsProductBound.pow_card_le (n : ι → ℕ) (ℓ b : ℕ) (hb : 0 < b) (hn : ∀ i, n i ≤ b) :
    IsProductBound n ℓ (b ^ ℓ) :=
  sorry

/-- Source-visible data packaging the product bound witness: a specific modulus family `n` together
with an explicit numerical bound `P` and a proof that `P` dominates the product of every at most `ℓ`
of the moduli. Unlike the `Prop` predicate `IsProductBound`, this bundles the concrete data `P` so that the
bound value travels with the moduli it bounds. -/
structure ClearsProductBound (ι : Type u) (n : ι → ℕ) (ℓ : ℕ) where
  /-- The specified upper bound `P` on the products of at most `ℓ` moduli. -/
  bound : ℕ
  /-- The product bound: `bound` dominates the product of any at most `ℓ` of the moduli. -/
  isBound : IsProductBound n ℓ bound

/-- Companion constructor for `ClearsProductBound`: bundle an explicit bound `P` with a proof of
the product bound, yielding the concrete data-carrying witness. -/
def ClearsProductBound.ofBound {n : ι → ℕ} {ℓ : ℕ} (P : ℕ)
    (h : IsProductBound n ℓ P) : ClearsProductBound ι n ℓ :=
  ⟨P, h⟩

/-- Companion spec for `ClearsProductBound`: the stored bound is a valid `IsProductBound` for the
stored moduli, exposing the defining content for downstream consumers. -/
theorem ClearsProductBound.isBound_iff {n : ι → ℕ} {ℓ : ℕ} (b : ClearsProductBound ι n ℓ) :
    IsProductBound n ℓ b.bound ↔
      ∀ s : Finset ι, s.card ≤ ℓ → ∏ i ∈ s, n i ≤ b.bound :=
  sorry

/-- Companion projection for `ClearsProductBound`: the bundled bound `P` dominates the product of
any subfamily of at most `ℓ` stored moduli, in the shape used by Algorithm 4.8.1. -/
theorem ClearsProductBound.prod_le {n : ι → ℕ} {ℓ : ℕ} (b : ClearsProductBound ι n ℓ)
    (s : Finset ι) (hs : s.card ≤ ℓ) :
    (∏ i ∈ s, n i) ≤ b.bound :=
  sorry

end CRTWithErrors

/-! Anchor checks: the labeled owner and its companion bundle. -/
#check @CRTWithErrors.IsProductBound
#check @CRTWithErrors.IsProductBound_iff
#check @CRTWithErrors.IsProductBound.zero
#check @CRTWithErrors.IsProductBound.univ
#check @CRTWithErrors.IsProductBound.mono
#check @CRTWithErrors.IsProductBound.prod_le
#check @CRTWithErrors.maxCardProduct
#check @CRTWithErrors.isProductBound_maxCardProduct
#check @CRTWithErrors.IsProductBound.of_maxCardProduct_le
#check @CRTWithErrors.IsProductBound.pow_card_le
#check @CRTWithErrors.ClearsProductBound
#check @CRTWithErrors.ClearsProductBound.ofBound
#check @CRTWithErrors.ClearsProductBound.isBound_iff
#check @CRTWithErrors.ClearsProductBound.prod_le
#check @Finset.prod_le_pow_card
