/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_8_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_8_1

/-!
# Assumption 4.8.2 (source §4.6.2, "Chinese remaindering with errors"): the size hypothesis
`n > 2 M P ^ 2`

Shoup §4.6.2, immediately after introducing the product bound `P` of Definition 4.8.2, imposes the
standing size assumption

> Further, let us assume that `n > 2MP^2`.

Here `n` is the CRT modulus `n = ∏ i, n i` of the pairwise-coprime family `n 1, …, n k`, `M` is the
bound `0 ≤ a ≤ M` on the encoded message `a`, and `P` is the Definition 4.8.2 upper bound on the
product of any `ℓ` of the moduli. This assumption is consumed by the correctness claim of Algorithm
4.8.1 (`decode_correct`), whose hypothesis is the literal inequality `2 * M * P ^ 2 < ∏ i, n i`.

## Translation

The source introduces no carrier, map, or operation: it constrains the existing numeric parameters
by one arithmetic inequality. The faithful formal owner is therefore a `Prop`-valued predicate over
the unbundled modulus family `n : ι → ℕ` with explicit numeric parameters `ℓ`, `M`, `P`, mirroring
the sibling bound predicates `CRTWithErrors.IsProductBound` (Definition 4.8.2) and
`GoodBadPositions.IsWithinBadBound` (Assumption 4.8.1). The inequality `2 * M * P ^ 2 < ∏ i, n i`
is retained verbatim; `ℓ` stays an explicit parameter because it ties `P` to the product bound of
Definition 4.8.2. Companions expose the unfolding (`IsDecodingSizeBound_iff`), the transport in the
moduli (`IsDecodingSizeBound.mono`) and in `P`/`M` (`IsDecodingSizeBound.mono_P`), and the bridge
to the `CRTWithErrorsAlgorithm` owner used by `decode_correct`. The source parenthetical "(e.g., we
could take `P` to be the product of the `ℓ` largest numbers)" is already owned upstream by
`CRTWithErrors.isProductBound_maxCardProduct` (Definition 4.8.2), so it is reused rather than
restated here. Statements only; every proof body is `:= sorry`.
-/

public section

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι]

/-- Assumption 4.8.2 (source §4.6.2): the CRT modulus `n = ∏ i, n i` exceeds the decoding threshold
`2 * M * P ^ 2`, the standing size hypothesis `n > 2MP²` of the source. The moduli `n` are read as
the unbundled family `n : ι → ℕ`; `ℓ`, `M`, `P` are explicit parameters because they are specified,
noncanonical numeric choices. The inequality itself is the entire content of the assumption. -/
def IsDecodingSizeBound (n : ι → ℕ) (ℓ M P : ℕ) : Prop :=
  2 * M * P ^ 2 < ∏ i, n i

/-- Companion spec for Assumption 4.8.2: the predicate `IsDecodingSizeBound n ℓ M P` unfolds to the
source's verbatim inequality `2 * M * P ^ 2 < ∏ i, n i`, i.e. `n > 2MP²` for `n = ∏ i, n i`. -/
theorem IsDecodingSizeBound_iff (n : ι → ℕ) (ℓ M P : ℕ) :
    IsDecodingSizeBound n ℓ M P ↔ 2 * M * P ^ 2 < ∏ i, n i :=
  sorry

/-- Transport of the size hypothesis in the moduli: a pointwise larger modulus family still
satisfies `IsDecodingSizeBound`, since the product `∏ i, n i` does not decrease. Used to weaken or
instantiate the standing assumption of Algorithm 4.8.1. -/
theorem IsDecodingSizeBound.mono {n n' : ι → ℕ} (ℓ M P : ℕ) (hn : ∀ i, n i ≤ n' i) :
    IsDecodingSizeBound n ℓ M P → IsDecodingSizeBound n' ℓ M P :=
  sorry

/-- Transport and weakening of the size hypothesis in the numerical bounds: a larger `P` or a larger
message bound `M` strengthens the threshold `2 * M * P ^ 2`, so a bound at the larger parameter values implies one at the smaller values. -/
theorem IsDecodingSizeBound.mono_P (n : ι → ℕ) (ℓ : ℕ) {M P M' P' : ℕ} (hM : M ≤ M')
    (hP : P ≤ P') : IsDecodingSizeBound n ℓ M' P' → IsDecodingSizeBound n ℓ M P :=
  sorry

end CRTWithErrors

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι]

/-- Bridge from Assumption 4.8.2 to the Algorithm 4.8.1 owner: the standing size hypothesis holds
for the algorithm's modulus family `alg.n`, error bound `alg.l`, message bound `alg.M`, and product
bound `alg.P` exactly when the literal inequality `2 * alg.M * alg.P ^ 2 < ∏ i, alg.n i` holds — the
shape consumed by `decode_correct`. -/
theorem CRTWithErrorsAlgorithm.satisfiesSizeBound_iff [DecidableEq ι]
    (alg : CRTWithErrorsAlgorithm ι) :
    IsDecodingSizeBound alg.n alg.l alg.M alg.P ↔
      2 * alg.M * alg.P ^ 2 < ∏ i, alg.n i :=
  sorry

end CRTWithErrors

/-! Anchor checks: the labeled owner, its companions, the algorithm bridge, and the reused
Definition 4.8.2 product-bound API. -/
#check @CRTWithErrors.IsDecodingSizeBound
#check @CRTWithErrors.IsDecodingSizeBound_iff
#check @CRTWithErrors.IsDecodingSizeBound.mono
#check @CRTWithErrors.IsDecodingSizeBound.mono_P
#check @CRTWithErrors.CRTWithErrorsAlgorithm.satisfiesSizeBound_iff
#check @CRTWithErrors.IsProductBound
#check @CRTWithErrors.maxCardProduct
#check @CRTWithErrors.isProductBound_maxCardProduct
#check @CRTWithErrors.CRTWithErrorsAlgorithm
#check @CRTWithErrors.CRTWithErrorsAlgorithm.decode_correct
