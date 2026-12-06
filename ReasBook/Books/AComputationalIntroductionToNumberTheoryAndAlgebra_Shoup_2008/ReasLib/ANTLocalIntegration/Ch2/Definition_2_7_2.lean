/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_2_ResidueOrder
public import Mathlib.Data.ZMod.Units

/-!
# Definition 2.7.2: characterizing the multiplicative order

Source (Shoup, §2.7 "Euler's theorem and Fermat's little theorem"):

> Thus, we can characterize the multiplicative order of `α` as the smallest positive integer `k`
> such that `α ^ k = 1`.

Translation dictionary: the unit group `Z*_n` is `(ZMod n)ˣ` and the multiplicative order of a unit
`α` is mathlib's `orderOf α`. The source's smallest-positive-exponent characterization is stated
below as `isMultOrder_iff_pow_eq_one`, matching mathlib's canonical `orderOf_eq_iff` together with
the identification `IsMultOrder α k ↔ k = orderOf α` of Definition 2.7.1. The residue-level datum
`residueOrder n a ha` and its characterization `residueOrder_eq_iff` live in the foundation module
`Definition_2_7_2_ResidueOrder`; a residue class `a : ZMod n` with `gcd(a, n) = 1` is a unit
`IsUnit a`, and the congruence `a ^ k ≡ 1 (mod n)` is the equality `a ^ k = 1` in `ZMod n`.
-/

public section

/-- Definition 2.7.2: for a unit `α ∈ Z*_n` and a positive integer `k`, `k` is the multiplicative
order of `α` if and only if `α ^ k = 1` and no positive exponent `m < k` satisfies `α ^ m = 1`; this
is the source's characterization of the multiplicative order as the smallest positive `k` with
`α ^ k = 1`. -/
theorem isMultOrder_iff_pow_eq_one (n k : ℕ) (α : (ZMod n)ˣ) (hk : 0 < k) :
    IsMultOrder α k ↔ α ^ k = 1 ∧ ∀ m, m < k → 0 < m → α ^ m ≠ 1 :=
  sorry

/-- Definition 2.7.2, residue form for a natural number: for `x` coprime to `n` (so that its
residue is a unit of `ZMod n`) and a positive `k`, the residue's multiplicative order is `k` if and
only if `x ^ k ≡ 1 (mod n)` and no positive `m < k` satisfies `x ^ m ≡ 1 (mod n)`. -/
theorem residueOrder_natCast (x n k : ℕ) (hcop : Nat.Coprime x n) (hk : 0 < k) :
    residueOrder n (x : ZMod n) ((ZMod.isUnit_iff_coprime x n).2 hcop) = k ↔
      (x : ZMod n) ^ k = 1 ∧ ∀ m, m < k → 0 < m → (x : ZMod n) ^ m ≠ 1 :=
  sorry

-- Canonical reuse (not restated): mathlib's `orderOf_eq_iff` is exactly the source
-- characterization `orderOf x = k ↔ x ^ k = 1 ∧ ∀ m < k, 0 < m → x ^ m ≠ 1` for `0 < k`.
#check @orderOf_eq_iff
