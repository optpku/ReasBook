/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_7_SqrtMod
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exercise 12.6.7 (source EXERCISE 12.8): square roots modulo primes `p ≡ 5 (mod 8)`

Source (Shoup, §12, EXERCISE 12.8; the item metadata labels it `Exercise 12.6.7`): show how to
deterministically compute square roots modulo primes `p ≡ 5 (mod 8)` in time
`O(len(p)^3)`.

Formalization map. `Z_p^*` is the unit group `(ZMod p)ˣ`, and `len` is the source's digit length
`ZMod.sourceLength p = Nat.size p`, which is the source formula `len(0) = 1` and
`len(p) = ⌊log₂ p⌋ + 1` for `0 < p`. The
noncanonical choice of a square root `I` of `-1` is an explicit parameter with the hypothesis
`I * I = -1`. The computation is:
- the unit-level data owner `ZMod.sqrtModFiveEight p I a` of the sibling module
  `Ch12.Exercise_12_6_7_SqrtMod`, `a ^ ((p + 3) / 8) * I ^ d` with `d ∈ {0, 1}` recording whether
  `a ^ ((p - 1) / 4) = -1` in `Z_p^*`;
- its natural-representative bridge `ZMod.sqrtModFiveEightResidue p I x hx`, a concrete `ℕ` root
  obtained by reducing the constructed unit root modulo `p`.
The computation is a square root exactly for quadratic-residue inputs; arbitrary units need not be
squares, so the labeled statements carry the source hypothesis `IsSquare`. On the source's domain
a nonzero quadratic residue is presented as a natural residue `x` coprime to `p` whose image
`ZMod.unitOfCoprime x hx` in `Z_p^*` is a square (`IsSquare (ZMod.unitOfCoprime x hx)`), so that
the input is exactly a square in the group in which the computation takes place. The main labeled
entry `exercise_12_6_7` is the source congruence `r ^ 2 ≡ x [ZMOD p]` for the computed
representative `r`; the companion `exercise_12_6_7_isSquare` records the existential form tied to
that same `r`, and `exercise_12_6_7_cost` records the source's `O(len(p)^3)` bound. Digit-length
facts about `len` are kept only as foundation companions (`ZMod.sourceLength_eq_natSize`,
`ZMod.sourceLength_eq_log2_add_one`). The cost measured in
`exercise_12_6_7_cost` is the elementary group-operation count `ZMod.sqrtModFiveEightPowCost p` of
the concrete repeated-squaring evaluator, including the preliminary powering, the comparison
`a ^ ((p - 1) / 4) = -1`, and the correction branch; it is not a bit-level runtime bound. Constants
are absorbed by `O`, so `O(len(p)^3)` holds as `p → ∞`.
Primality is supplied as `[Fact p.Prime]` so that the prime-modulus field and finiteness instances
are available downstream.

Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

open Filter Asymptotics

/-- Exercise 12.6.7 (source EXERCISE 12.8, §12): deterministic square roots modulo primes
`p ≡ 5 (mod 8)`. For a prime `p ≡ 5 (mod 8)`, a chosen square root `I` of `-1` in
`Z_p^* = (ZMod p)ˣ` (`I * I = -1`), and a nonzero quadratic residue `x` modulo `p`, presented as a
natural residue `x` coprime to `p` whose image `ZMod.unitOfCoprime x hx` in `Z_p^*` is a square,
the computed representative `r = ZMod.sqrtModFiveEightResidue p I x hx` (which is the residue of
`ZMod.sqrtModFiveEight p I (ZMod.unitOfCoprime x hx)`) satisfies `r ^ 2 ≡ x [ZMOD p]`. -/
theorem exercise_12_6_7 (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (I : (ZMod p)ˣ) (hI : I * I = -1) (x : ℕ) (hx : Nat.Coprime x p)
    (h_square : IsSquare (ZMod.unitOfCoprime x hx)) :
    ZMod.sqrtModFiveEightResidue p I x hx ^ 2 ≡ x [ZMOD p] :=
  sorry

/-- Companion of `exercise_12_6_7`: for a prime `p ≡ 5 (mod 8)`, a square root `I` of `-1`, and a
natural residue `x` modulo `p` whose image `ZMod.unitOfCoprime x hx` in `Z_p^*` is a square, there
exists a natural representative `r` of a square root of `x` modulo `p`; the witness is tied to the
computed output `ZMod.sqrtModFiveEightResidue p I x hx`, not an anonymous search result. -/
theorem exercise_12_6_7_isSquare (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (I : (ZMod p)ˣ) (hI : I * I = -1) (x : ℕ) (hx : Nat.Coprime x p)
    (h_square : IsSquare (ZMod.unitOfCoprime x hx)) :
    ∃ r : ℕ, r = ZMod.sqrtModFiveEightResidue p I x hx ∧ r ^ 2 ≡ x [ZMOD p] :=
  sorry

/-- Exercise 12.6.7 (source EXERCISE 12.8 time clause): `O(len(p)^3)`, where `len` is the
source's digit length `ZMod.sourceLength p = Nat.size p` and the cost is the concrete elementary
group-operation count `ZMod.sqrtModFiveEightPowCost p` of the actual repeated-squaring evaluator:
the two powers `a ^ ((p + 3) / 8)` and `a ^ ((p - 1) / 4)`, the comparison
`a ^ ((p - 1) / 4) = -1`, and the correction branch `I ^ (if ... then 1 else 0)`. This counts
group operations in the abstract model (each assumed to cost one step, constants hidden in the
`O`), not bit-level arithmetic or Turing-machine runtime. The estimate is along `Filter.atTop`,
i.e. for `len(p) → ∞`. -/
theorem exercise_12_6_7_cost :
    (fun q : ℕ ↦ ((ZMod.sqrtModFiveEightPowCost q : ℕ) : ℝ))
      =O[Filter.atTop] (fun q : ℕ ↦ ((ZMod.sourceLength q ^ 3 : ℕ) : ℝ)) :=
  sorry

-- Canonical anchors for Exercise 12.6.7: the existing root owners and cost idiom.

/-- Compute a square root of -1 by exponentiating 2. The input to the algorithm is p and x. -/
def exercise_12_6_7_sqrt (p : ℕ) [Fact p.Prime] (x : ℕ) : ZMod p :=
  let u : ZMod p := (x : ZMod p) ^ ((p + 3) / 8)
  if u ^ 2 = (x : ZMod p) then u else (2 : ZMod p) ^ ((p - 1) / 4) * u

theorem exercise_12_6_7_sqrt_correct (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (x : ℕ) (hx : IsSquare (x : ZMod p)) :
    exercise_12_6_7_sqrt p x ^ 2 = (x : ZMod p) := by sorry

def exercise_12_6_7_bitCost (p : ℕ) : ℕ :=
  (2 * (Nat.size ((p + 3) / 8) + Nat.size ((p - 1) / 4)) + 2) * ZMod.sourceLength p ^ 2

theorem exercise_12_6_7_full_cost :
    ∃ C : ℕ, 0 < C ∧ ∀ p : ℕ, p.Prime → p % 8 = 5 →
      exercise_12_6_7_bitCost p ≤ C * ZMod.sourceLength p ^ 3 := by sorry

#check ZMod.sqrtModFiveEight
#check ZMod.sqrtModFiveEight_eq_pow
#check ZMod.sqrtModFiveEightResidue
#check ZMod.sqrtModFiveEightResidue_eq
#check ZMod.sqrtModFiveEightResidue_lt
#check ZMod.sqrtModFiveEightResidue_sq
#check ZMod.sqrtModFiveEight_sq
#check ZMod.sqrtModFiveEightWithUnitOfCoprime
#check ZMod.isSquare_iff_exists_sqrtModFiveEight
#check ZMod.sqrtModFiveEightCostBound
#check ZMod.sqrtModFiveEightPowCost
#check ZMod.sqrtModFiveEightPowCost_le_costBound
#check ZMod.exponentOfPowOps
#check ZMod.exponentOfPowOps_eq
#check ZMod.exponentOfPowOps_pos
#check ZMod.sqrtModFiveEightPowCost_le
#check ZMod.sourceLength
#check ZMod.sourceLength_eq_natSize
#check ZMod.sourceLength_eq_log2_add_one
#check ZMod.sourceLength_ge_log2_add_one
#check Nat.size
#check Asymptotics.IsBigO

end
