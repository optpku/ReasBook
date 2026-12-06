/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_22_PerfectPower
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_21

/-!
# Exercise 3.7.22: deciding whether `n` is a perfect power and finding the least base

The source (Exercise 3.31) reads:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 82.





The chapter carries `len` as `Nat.size`, the bit length (Definition 3.7.1, with the
`Int.bitLength` owner on `ℤ` and `Nat.size` on `ℕ`), and the previous exercise (3.30) supplies the
`e`-th root `⌊n ^ (1 / e)⌋`; here that root is mathlib's `Nat.nthRoot`, with the exact
characterization `Nat.exists_pow_eq_iff'`.

The reusable data owners live in `Ch3.Exercise_3_7_22_PerfectPower`: the exponent range
`Nat.perfectPowerExponentRange n = {2, …, Nat.log2 n}`, the decidable per-exponent test
`Nat.isPerfectPowerExponent n b`, the largest exponent `Nat.maxPerfectPowerExponent n`, and the
least base `Nat.leastPerfectPowerBase n`. This target file records the labeled source-facing
entries: the definition of a perfect power, the search-range reduction that makes the algorithm
finite, the per-candidate root test, the existence and characterization of the least base `a` (the
`a` "as small as possible" with its companion `b`), and the `O (ℓ ^ 3 * len ℓ)` cost clause.
-/

public section

namespace Nat

/-- Exercise 3.7.22 (1) (definition): an integer `n > 1` is a *perfect power* if `n = a ^ b` for
some integers `a > 1` and `b > 1`, i.e. `n > 1` and `∃ a b, 1 < a ∧ 1 < b ∧ a ^ b = n`. -/
def IsPerfectPower (n : ℕ) : Prop :=
  1 < n ∧ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n

/-- Exercise 3.7.22 (2) (defining characterization): the source's definition, `n` is a perfect
power iff `1 < n` and `n = a ^ b` for some `a > 1` and `b > 1`. -/
theorem isPerfectPower_iff (n : ℕ) :
    IsPerfectPower n ↔ 1 < n ∧ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n :=
  sorry

/-- Exercise 3.7.22 (3) (search range): the exponent `b` of a representation `n = a ^ b` with
`a > 1` satisfies `2 ≤ b ≤ Nat.log2 n = ⌊log₂ n⌋`, since `a ≥ 2` forces `2 ^ b ≤ a ^ b = n`. Thus
the source's algorithm need only scan the finite exponent range
`Nat.perfectPowerExponentRange n = {2, …, Nat.log2 n}`. -/
theorem perfectPowerExponent_le_log2 {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a ^ b = n) :
    b ≤ Nat.log2 n :=
  sorry

/-- Exercise 3.7.22 (4) (search range, membership form): `b` lies in the scanned range
`Nat.perfectPowerExponentRange n` exactly when `2 ≤ b ∧ b ≤ Nat.log2 n`. -/
theorem mem_perfectPowerExponentRange {n b : ℕ} :
    b ∈ perfectPowerExponentRange n ↔ 2 ≤ b ∧ b ≤ Nat.log2 n :=
  sorry

/-- Exercise 3.7.22 (5) (per-candidate root test): using the previous exercise's `b`-th root
`⌊n ^ (1 / b)⌋ = Nat.nthRoot b n`, the candidate `b` admits a base `a` with `a ^ b = n` exactly when
that root already works, `(Nat.nthRoot b n) ^ b = n`. This is the test
`Nat.isPerfectPowerExponent n b` at the heart of the source's iteration. -/
theorem exists_pow_eq_iff_nthRoot_pow {n b : ℕ} (hb : b ≠ 0) :
    (∃ a : ℕ, a ^ b = n) ↔ (Nat.nthRoot b n) ^ b = n :=
  sorry

/-- Exercise 3.7.22 (6) (test matches the exponent range): for `n > 1` and `2 ≤ b`, the candidate
`b` is an exponent of `n` exactly when the source's test succeeds, i.e.
`(∃ a, 1 < a ∧ a ^ b = n) ↔ Nat.isPerfectPowerExponent n b = true`. The side condition `1 < n`
(the source's `n > 1`) is required: at `n = 1` the test succeeds for every `b` while no base `a > 1`
exists. -/
theorem isPerfectPowerExponent_iff {n b : ℕ} (hn : 1 < n) (hb : 2 ≤ b) :
    (∃ a : ℕ, 1 < a ∧ a ^ b = n) ↔ Nat.isPerfectPowerExponent n b = true :=
  sorry

/-- Exercise 3.7.22 (7) (decision criterion): `n` is a perfect power exactly when some exponent in
the scanned range `Nat.perfectPowerExponentRange n = {2, …, Nat.log2 n}` passes the root test, i.e.
`∃ b ∈ perfectPowerExponentRange n, (Nat.nthRoot b n) ^ b = n`. This is the correctness of the
source's decision procedure. -/
theorem isPerfectPower_iff_exists_exponent (n : ℕ) :
    IsPerfectPower n ↔
      ∃ b ∈ perfectPowerExponentRange n, (Nat.nthRoot b n) ^ b = n := by
  constructor
  · rintro ⟨hn, a, b, ha, hb, hpow⟩
    have bd : b ≤ n.log2 := (Nat.le_log2 (by omega)).mpr <| calc
      2 ^ b ≤ a ^ b := Nat.pow_le_pow_left (by omega) b
      _ = n := hpow
    refine ⟨b, ?_, (Nat.exists_pow_eq_iff' (by omega)).mp ⟨a,hpow⟩⟩
    simpa only [perfectPowerExponentRange,Finset.mem_Icc] using
      (show 2 ≤ b ∧ b ≤ n.log2 from ⟨by omega, bd⟩)
  · rintro ⟨b, hb, hpow⟩
    rw [perfectPowerExponentRange,Finset.mem_Icc] at hb
    have nnz : n ≠ 0 := by
      intro z
      subst n
      rw [Nat.log2_zero] at hb
      omega
    have hn : 1 < n := by
      have pow : (2:ℕ)^2 ≤ n :=
        (Nat.pow_le_pow_right (by decide) hb.1).trans ((Nat.le_log2 nnz).mp hb.2)
      omega
    have ha : 1 < Nat.nthRoot b n := by
      by_contra h
      have le : Nat.nthRoot b n ≤ 1 := by omega
      have small : (Nat.nthRoot b n) ^ b ≤ 1 := by
        simpa using Nat.pow_le_pow_left le b
      omega
    exact ⟨hn, Nat.nthRoot b n, b, ha, by omega, hpow⟩

/-- Exercise 3.7.22 (8) (least base, attainability): when `n` is a perfect power, the returned pair
`(Nat.leastPerfectPowerBase n, Nat.maxPerfectPowerExponent n)` is a genuine representation — the
base exceeds `1`, the exponent exceeds `1`, and `a ^ b = n` — so the algorithm's output always
witnesses `n = a ^ b` with `a > 1` and `b > 1`. -/
theorem leastPerfectPowerBase_spec {n : ℕ} (h : IsPerfectPower n) :
    1 < Nat.leastPerfectPowerBase n ∧ 1 < Nat.maxPerfectPowerExponent n ∧
      Nat.leastPerfectPowerBase n ^ Nat.maxPerfectPowerExponent n = n :=
  sorry

/-- Exercise 3.7.22 (9) (least base, minimality): the base `Nat.leastPerfectPowerBase n` is *as
small as possible*: it is bounded by every base `a' > 1` of any representation `n = a' ^ b'` with
`b' > 1`. Together with `leastPerfectPowerBase_spec` this is the source's requirement that the
returned `a` be the least base, i.e. the base of the largest exponent. -/
theorem leastPerfectPowerBase_min {n a' b' : ℕ} (h : IsPerfectPower n) (ha' : 1 < a')
    (hb' : 1 < b') (hpow : a' ^ b' = n) : Nat.leastPerfectPowerBase n ≤ a' :=
  sorry

/-- Exercise 3.7.22 (10) (largest exponent): the companion exponent `Nat.maxPerfectPowerExponent n`
is the largest exponent of `n`: it is itself an exponent of `n`, and it dominates every exponent
`b' > 1` of a representation `n = a' ^ b'`. This is the form in which the least base is realized as
`n ^ (1 / b)` at the largest `b`. -/
theorem maxPerfectPowerExponent_spec {n : ℕ} (h : IsPerfectPower n) :
    Nat.isPerfectPowerExponent n (Nat.maxPerfectPowerExponent n) = true ∧
      ∀ b' : ℕ, 1 < b' → (∃ a' : ℕ, 1 < a' ∧ a' ^ b' = n) →
        b' ≤ Nat.maxPerfectPowerExponent n :=
  sorry

/-- Exercise 3.7.22 (11) (cost): the source's algorithm runs in time `O (ℓ ^ 3 * len ℓ)` with
`ℓ := len n`. The scanned range `perfectPowerExponentRange n` has `O (ℓ)` exponents, each root
test `Nat.nthRoot b n` costs the previous exercise's `O (ℓ ^ 3 / b) ⊆ O (ℓ ^ 3)`, and comparing
`(Nat.nthRoot b n) ^ b` against `n` costs `O (len ℓ)`, so the total is bounded by a fixed multiple
of `ℓ ^ 3 * len ℓ = Nat.size n ^ 3 * (Nat.size n).size`. Stated as the explicit-constant existence
form so no cost model is assumed beyond the chapter's unit-cost RAM bound. -/
theorem perfectPowerSearch_cost_spec (n : ℕ) (hn : 1 < n) :
    ∃ C : ℕ, 0 < C ∧ perfectPowerSearchSteps n ≤ C * Nat.size n ^ 3 * (Nat.size n).size :=
  sorry

/-- The output is zero for a non-power and otherwise gives the least base and its exponent. -/
def perfectPowerOutput (n : ℕ) : List ℤ :=
  if maxPerfectPowerExponent n ≤ 1 then [0]
  else [1, (leastPerfectPowerBase n : ℤ), (maxPerfectPowerExponent n : ℤ)]

theorem perfectPower_actual_RAM :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ n : ℕ, 1 < n →
        ANTLocal.IntRAM.ComputesWithin code [(n : ℤ)] (perfectPowerOutput n)
          ((K : ℝ) * (n.size : ℝ)^3 * n.size.size) C d :=
  sorry

end Nat

-- Canonical mathlib and chapter anchors for this item: the perfect-power predicate and its data
-- owners, the integer `b`-th root `⌊n ^ (1 / b)⌋`, the bit length `len`, and the exponent bound.
#check Nat.IsPerfectPower
#check Nat.isPerfectPower_iff
#check Nat.perfectPowerExponentRange
#check Nat.isPerfectPowerExponent
#check Nat.maxPerfectPowerExponent
#check Nat.leastPerfectPowerBase
#check Nat.isPerfectPower_iff_exists_exponent
#check Nat.leastPerfectPowerBase_spec
#check Nat.leastPerfectPowerBase_min
#check Nat.maxPerfectPowerExponent_spec
#check Nat.perfectPowerSearchSteps
#check Nat.perfectPowerSearch_cost_spec
#check Nat.nthRoot
#check Nat.exists_pow_eq_iff'
#check Nat.le_nthRoot_iff
#check Nat.nthRoot_pow
#check Nat.size
#check Nat.log2
#check Int.bitLength

end
