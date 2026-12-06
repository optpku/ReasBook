/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# Big-O estimates with an implied constant read at a chosen base

This module is the reusable foundation for `Ch3/Remark_3_7_10.lean` (source Remark 3.7.10, the
caveat after the Theorem 3.3 summary of §3.3.5). The remark observes that the running-time bounds of
Theorem 3.3 "do not explicitly refer to the base `B`" of the sign-and-digit implementation, but that
"the choice of `B` affects the values of the implied big-O constants": in theory no single fixed
base matters, while in practice the hidden constant depends on `B`.

The source gives no numeric formula for the implied constant as a function of `B`. The owner below
therefore records exactly the qualitative content: `f` is bounded along the filter `l` by `g` with
an implied constant that is supplied by a family `c : ℕ → ℝ` read at the base `B`, i.e.
`IsBigOWith (c B) l f g`. The constant-erasing bridge to mathlib's `Asymptotics.IsBigO` is where the
"in theory, this is of no significance" clause lives, since the erased conclusion mentions no base.
-/

open Filter Asymptotics

public section

namespace Ch3

/-- A dense base-`B` digit count of an integer: `0` for `a = 0` and `Nat.clog B |a|` otherwise,
i.e. the least `k` with `|a| ≤ B ^ k`, the number of base-`B` digits of `|a|`. For `1 < B` this is
`⌊log_B |a|⌋ + 1`; unlike `Int.baseBDigitCount`, the count depends on the base `B`. -/
def denseDigitCount (B : ℕ) (a : ℤ) : ℕ :=
  if a = 0 then 0 else Nat.clog B a.natAbs

/-- Defining property of `denseDigitCount`: it is `0` at zero and `Nat.clog B |a|` otherwise. -/
theorem denseDigitCount_eq (B : ℕ) (a : ℤ) :
    denseDigitCount B a = if a = 0 then 0 else Nat.clog B a.natAbs :=
  sorry

/-- In base `2` the dense digit count is `0` at zero and mathlib's binary size `Nat.size |a|`
(`a.natAbs.size`) otherwise, which for `a ≠ 0` is the source's binary length `len a`. -/
theorem denseDigitCount_two (a : ℤ) :
    denseDigitCount 2 a = if a = 0 then 0 else a.natAbs.size :=
  sorry

/-- The base-`B` digit scale of an integer, read as a real: `denseDigitCount B n`, with the count
of zero set to `0`. This is the size unit in which the running-time bounds of Theorem 3.3 are
stated, `len n` being the special case `B = 2`. -/
noncomputable def baseDigitScale (B : ℕ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else (Nat.clog B n.natAbs : ℝ)

/-- Defining property of `baseDigitScale`: it is `0` at zero and `Nat.clog B |n|` otherwise. -/
theorem baseDigitScale_eq (B : ℕ) (n : ℤ) :
    baseDigitScale B n = if n = 0 then 0 else (Nat.clog B n.natAbs : ℝ) :=
  sorry

/-- The base-`B` digit scale of a nonzero integer is strictly positive for every base `B : ℕ`,
since a nonzero natural number has at least one base-`B` digit for any base. -/
theorem baseDigitScale_pos {B : ℕ} {n : ℤ} (hn : n ≠ 0) : 0 < baseDigitScale B n :=
  sorry

/-- The base-`B` digit scale grows linearly: in base `4` the number `2 ^ m` needs exactly
`m / 2 + m % 2` digits, so doubling the exponent adds one digit and doubling the argument adds two.
This is the concrete form of the source's observation that changing `B` multiplies the number of
digits, hence the implied constant, by a factor depending on the base. -/
theorem clog_four_two_pow (m : ℕ) : Nat.clog 4 (2 ^ m) = m / 2 + m % 2 :=
  sorry

/-- A bound on the base-`2 ^ lenB` digit count in terms of the base-free binary length: for
`lenB > 1`, the number of base-`2 ^ lenB` digits of `a` is at most `lenB` times `len a`
(`Int.bitLength a`). The displayed `O(len a)`-type bounds of Theorem 3.3 therefore mention no
base; only the implied constant carries the factor `lenB`. -/
theorem denseDigitCount_pow_two_le (lenB : ℕ) (h_lenB : 1 < lenB) (a : ℤ) :
    denseDigitCount (2 ^ lenB) a ≤ lenB * Int.bitLength a :=
  sorry

/-- `IsBigOWithBaseConstant B l f g` holds when `f` is bounded along the filter `l` by `g` with an
explicit constant that is a function `c : ℕ → ℝ` of the base, read at `B`: there is a family `c`
of constants with `Asymptotics.IsBigOWith (c B) l f g`. No formula for `c` is assumed; the
predicate records only that the implied constant may depend on the chosen base `B`. -/
def IsBigOWithBaseConstant {α : Type u} {β : Type v} [Norm β]
    (B : ℕ) (l : Filter α) (f g : α → β) : Prop :=
  ∃ c : ℕ → ℝ, IsBigOWith (c B) l f g

/-- Defining property of `IsBigOWithBaseConstant`: a base-indexed estimate is an explicit-constant
estimate whose constant is read at the base from some family `c : ℕ → ℝ`. -/
theorem isBigOWithBaseConstant_def {α : Type u} {β : Type v} [Norm β]
    {B : ℕ} {l : Filter α} {f g : α → β} :
    IsBigOWithBaseConstant B l f g = ∃ c : ℕ → ℝ, IsBigOWith (c B) l f g :=
  sorry

/-- Membership form of the defining property of `IsBigOWithBaseConstant`. -/
theorem mem_bigOWith_baseConstant_iff {α : Type u} {β : Type v} [Norm β]
    {B : ℕ} {l : Filter α} {f g : α → β} :
    IsBigOWithBaseConstant B l f g ↔ ∃ c : ℕ → ℝ, IsBigOWith (c B) l f g :=
  sorry

/-- The "in theory, this is of no significance" bridge: a base-indexed explicit-constant estimate
forgets the base and the constant, giving the base-free `f =O[l] g`. -/
theorem IsBigOWithBaseConstant.isBigO {α : Type u} {β : Type v} [Norm β]
    {B : ℕ} {l : Filter α} {f g : α → β}
    (h : IsBigOWithBaseConstant B l f g) : f =O[l] g :=
  sorry

/-- A concrete base-indexed certificate whose implied constant genuinely varies with the base: on
`ℤ → ℝ`, the function `n ↦ 2 ^ B * n` is bounded by `n ↦ 2 ^ B * (n + 1)` with constant
`baseIndexedConstant B = 2 ^ B` at every base, and that constant differs at base `1` and base `2`. -/
def baseIndexedConstant (B : ℕ) : ℝ := ((2 : ℝ) ^ B)

/-- Defining equation of the concrete base-indexed constant `baseIndexedConstant`. -/
theorem baseIndexedConstant_eq (B : ℕ) : baseIndexedConstant B = (2 ^ B : ℝ) :=
  sorry

/-- The concrete base-indexed constant is monotone in the base: at every base `B` it is at most its
value at the next base. -/
theorem baseIndexedConstant_mono_succ (B : ℕ) :
    baseIndexedConstant B ≤ baseIndexedConstant (B + 1) :=
  sorry

/-- Remark 3.7.10's "the choice of `B` affects the values of the implied big-O constants": the
implied constant `baseIndexedConstant B` of a base-indexed explicit-constant estimate is read at the
chosen base `B`, and it takes different values at base `1` and base `2`. -/
theorem baseIndexedEstimate_depends_on_base :
    baseIndexedConstant 1 ≠ baseIndexedConstant 2 :=
  sorry

end Ch3

end
