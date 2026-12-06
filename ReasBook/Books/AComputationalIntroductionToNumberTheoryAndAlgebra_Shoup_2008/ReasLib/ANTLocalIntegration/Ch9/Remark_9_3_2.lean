/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_3_1_StrictBounded

/-!
# Remark 9.3.2: reading an `ℓ`-bit string as a number in `{0, …, 2^ℓ - 1}`

The source remark observes that when `m` is a power of `2`, say `m = 2^ℓ`, a uniform draw from
`{0, …, m - 1}` can be obtained by drawing a random `ℓ`-bit string `σ` and interpreting it as the
integer `I(σ)` whose base-`2` representation is `σ`, that is,
`I(σ) = ∑_{i = 0}^{ℓ - 1} b_i 2^i` where `σ = b_{ℓ-1} b_{ℓ-2} … b_0`.

In the project's model the bit string is an `ExecutionPath ℓ = Fin ℓ → Bool`, the `i`-th bit
`w i` is `b_i` (so `w 0` is the least significant bit), and the integer is read in the codomain
`Fin (2 ^ ℓ)`. The existing `bitsToFin` already computes exactly this sum, so the remark is
recorded as a source-facing abbreviation with its sum formula and its uniformity law.
-/

open scoped BigOperators

@[expose] public section

namespace ProbabilisticAlgorithm

/-- Remark 9.3.2: the integer `I(σ)` attached to the `ℓ`-bit string `σ = w`, i.e. `w` read as a
base-`2` number. The value lies in `{0, …, 2^ℓ - 1}`, carried by the codomain `Fin (2 ^ ℓ)`; it is
the existing binary encoding `bitsToFin`, so that drawing a uniform `ℓ`-bit string and reading its
value gives a uniform draw from `{0, …, 2^ℓ - 1}`. -/
noncomputable abbrev bitStringValue (ℓ : ℕ) (w : ExecutionPath ℓ) : Fin (2 ^ ℓ) :=
  bitsToFin ℓ w

/-- The defining formula of Remark 9.3.2: the value of an `ℓ`-bit string `w` is the binary sum
`∑ i, b_i 2^i`, where `b_i` is the `i`-th bit `w i`. -/
theorem bitStringValue_apply (ℓ : ℕ) (w : ExecutionPath ℓ) :
    (bitStringValue ℓ w : ℕ) =
      ∑ i : Fin ℓ, (if w i then 1 else 0) * 2 ^ (i : ℕ) :=
  rfl

/-- Remark 9.3.2 in list form: reading the bits of an `ℓ`-bit string in the order given by
`ExecutionPath.toList` gives the binary sum `∑ i, b_i 2^i`. -/
theorem bitStringValue_toList (ℓ : ℕ) (w : ExecutionPath ℓ) :
    (bitStringValue ℓ w : ℕ) = (w.toList.mapIdx fun i b ↦ (if b then 1 else 0) * 2 ^ i).sum :=
  sorry

/-- Remark 9.3.2: reading the value of a uniform random `ℓ`-bit string yields a draw uniform on
`{0, …, 2^ℓ - 1}`. -/
theorem bitStringValue_hasUniformOutput (ℓ : ℕ) :
    HasUniformOutput (bitStringValue ℓ) :=
  bitsToFin_hasUniformOutput ℓ

end ProbabilisticAlgorithm
