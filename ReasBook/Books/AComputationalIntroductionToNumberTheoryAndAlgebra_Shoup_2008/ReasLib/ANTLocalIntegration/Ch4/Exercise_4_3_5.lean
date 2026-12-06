/-
Authors: Yankun Wang
-/

module
public import Mathlib.Data.List.OfFn

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_3_5_BatchInverse
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

/-!
# Exercise 4.3.5 (source Exercise 4.16): batch modular inversion

The source (Shoup, §4.3, Exercise 4.16) asks: given `α 1, …, α k ∈ ℤₙ*`, *show how to compute*
`α 1⁻¹, …, α k⁻¹` by computing **one** multiplicative inverse modulo `n`, and performing **fewer
than `3 k`** multiplications modulo `n`. The intended scheme (Montgomery's batch inversion) is
the classic two-pass argument:

* `α 1, …, α k ∈ ℤₙ*` means each `α i` is a *unit* of the ring `ZMod n`, i.e. `IsUnit α i`, and
  the source's round trip is exactly `IsUnit a ↔ a ∈ ℤₙ*`;
* compute the running prefix products `γ i = α 0 * ⋯ * α (i - 1)` (the data owner
  `ZMod.prefixProdBefore`);
* compute the **single** inverse `δ = (α 0 * ⋯ * α (k - 1))⁻¹` modulo `n` (the inverse of the
  total product `ZMod.prefixProd α`);
* walk back down: seed the running value with the single inverse and carry the trailing factors
  after `i`, so that `α i⁻¹ = γ i * (α (i + 1) * ⋯ * α (k - 1)) * δ` with
  `δ = (α 0 * ⋯ * α (k - 1))⁻¹`; this costs two multiplications per index, so `1 + 2 k < 3 k`
  multiplications in total.

The reusable data owners and the arithmetic identities behind this scheme live in
`Ch4.Exercise_4_3_5_BatchInverse`: the total product `ZMod.prefixProd`, the running prefix products
`ZMod.prefixProdBefore`, the trailing products `ZMod.suffixProd`, the running values
`ZMod.batchValues`, the computed inverses `ZMod.batchInverses`, and the multiplication counts
`ZMod.batchMultiplications` and `ZMod.batchMultiplicationBound`. This target file records the
labeled source-facing entries: the representation of the input family, the binary operation count,
the single-inverse computed, and the correctness and cost clauses of the exercise.

Clause map for this label:

* (1) the source's family `α 1, …, α k ∈ ℤₙ*` is a family of units `α : Fin k → (ZMod n)ˣ`, so the
  round-trip predicate `IsUnit` agrees with the membership reading;
* (2) the one multiplicative inverse modulo `n` that the scheme computes is `ZMod.prefixProd α`'s
  inverse;
* (3) the batch scheme returns the whole family of inverses, `α i * α i⁻¹ = 1`;
* (4) the cost clause: `fewer than 3 k` multiplications modulo `n`, here `2 k + 1 < 3 k`.

The source's `fewer than 3 k` is an operation-count claim about the described algorithm, not a
statement about the *minimum* achievable count, so the bound is asserted for the explicit scheme
`ZMod.batchMultiplications k = 2 * k + 1` rather than as an optimality claim.
-/

public section

namespace ZMod

/-- Exercise 4.3.5 (1): the source's hypothesis `α 1, …, α k ∈ ℤₙ*` is a family `Fin k → (ZMod n)ˣ`
of units of the ring `ZMod n`, and the source's own membership reading `a ∈ ℤₙ*` agrees with the
ring-theoretic predicate `IsUnit a`. An element of `ZMod n` has a multiplicative inverse modulo `n`
if and only if it is a unit, so the two readings of the input data coincide. -/
theorem isUnit_iff_mem_units (a : ZMod n) : IsUnit a ↔ ∃ u : (ZMod n)ˣ, (u : ZMod n) = a :=
  sorry

/-- Exercise 4.3.5 (2): the *one* multiplicative inverse modulo `n` computed by the source's scheme
is the inverse `(ZMod.prefixProd α)⁻¹` of the total product `α 0 * ⋯ * α (k - 1)`. Seeding
`ZMod.batchInverses` with it and reading off the first computed inverse recovers `α 0⁻¹`, the
inverse of the first factor: for the family `α 0, …, α (k - 1)`, the computed value
`ZMod.batchInverses α (ZMod.prefixProd α)⁻¹ ⟨0, hk⟩` equals the inverse of the leading factor
`α ⟨0, hk⟩`, so
`α ⟨0, hk⟩ * ZMod.batchInverses α (ZMod.prefixProd α)⁻¹ ⟨0, hk⟩ = 1`. All of `α 0⁻¹, …, α (k - 1)⁻¹`
are thus produced from a single inversion. The positivity hypothesis `0 < k` is forced by the
empty-family degenerate case, where there is no index `0 : Fin k`. -/
theorem batchInverses_single_inverse (α : Fin k → (ZMod n)ˣ) (hk : 0 < k) :
    (α ⟨0, hk⟩ : ZMod n) * (ZMod.batchInverses α (ZMod.prefixProd α)⁻¹ ⟨0, hk⟩ : ZMod n) = 1 :=
  sorry

/-- Exercise 4.3.5 (3): the batch scheme returns the entire family of inverses from the single
inverse of clause (2): seeded with `ZMod.prefixProd α`'s inverse, the computed value
`ZMod.batchInverses α (ZMod.prefixProd α)⁻¹ i` is a multiplicative inverse of `α i`, i.e.
`α i * α i⁻¹ = 1` modulo `n`. The seed is not arbitrary: the source computes only
`(α 0 * ⋯ * α (k - 1))⁻¹`. This is the correctness statement of the source's "show how to compute
`α 1⁻¹, …, α k⁻¹`". -/
theorem batchInverses_spec (α : Fin k → (ZMod n)ˣ) (i : Fin k) :
    (α i : ZMod n) * (ZMod.batchInverses α (ZMod.prefixProd α)⁻¹ i : ZMod n) = 1 :=
  sorry

/-- Exercise 4.3.5 (4): the cost clause. The source's scheme performs
`ZMod.batchMultiplications k = 2 * k + 1` multiplications modulo `n`, which is the single inversion
plus two multiplications per element, hence strictly fewer than `3 * k` for a family with
`k ≥ 2`: `2 * k + 1 < 3 * k` holds exactly when `1 < k`, so `fewer than 3 k multiplications
modulo n`. -/
theorem batchInverses_multiplications_lt (k : ℕ) (hk : 0 < k) :
    ZMod.batchMultiplications k < 3 * k :=
  sorry


/-- Return all inverses and separate counts of inversions and multiplications. -/
def batchInverseRun (n : ℕ) : List (ZMod n)ˣ → List (ZMod n)ˣ × ℕ × ℕ
  | [] => ([], 0, 0)
  | first :: rest =>
    let prefixes := rest.scanl (· * ·) first
    let seed := (prefixes.getLastD first)⁻¹
    let (running, out, mulCount) := (prefixes.zip rest).reverse.foldl
      (fun (running, out, count) (previousProduct, element) ↦
        (running * element, (previousProduct * running) :: out, count + 2))
      (seed, [], 0)
    (running :: out, 1, rest.length + mulCount)

theorem batchInverseRun_spec (n : ℕ) (inputs : List (ZMod n)ˣ) (h : inputs ≠ []) :
    let result := batchInverseRun n inputs
    result.1 = inputs.map (·⁻¹) ∧ result.2.1 = 1 ∧
      result.2.2 = batchMultiplications inputs.length ∧ result.2.2 < 3 * inputs.length := by
  sorry

end ZMod

-- Canonical anchors for this item: the unit group and units of `ZMod n`, the one inverse, and the
-- data owners of the batch scheme together with its correctness and cost companions.
#check IsUnit
#check ZMod.unitOfCoprime
#check ZMod.coe_unitOfCoprime
#check ZMod.val_coe_unit_coprime
#check ZMod.prefixProd
#check ZMod.prefixProdBefore
#check ZMod.batchValues
#check ZMod.suffixProd
#check ZMod.batchInverses
#check ZMod.batchMultiplications
#check ZMod.batchMultiplicationBound
#check ZMod.mul_batchInverses
#check ZMod.batchMultiplications_lt

end
