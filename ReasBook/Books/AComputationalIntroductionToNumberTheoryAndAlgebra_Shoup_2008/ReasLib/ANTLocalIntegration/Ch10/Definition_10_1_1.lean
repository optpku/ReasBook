/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_1_Nonzero
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_4_Test
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Definition 10.1.1 (Shoup §10.2): the general structure of a probabilistic primality test

Source (Shoup §10.2, before Theorem 10.1):

> Several probabilistic primality tests, including the Miller–Rabin test, have the following
> general structure. Define `Zₙ⁺` to be the set of non-zero elements of `Zₙ`; thus `|Zₙ⁺| = n - 1`,
> and if `n` is prime, `Zₙ⁺ = Zₙ*`. Suppose also that we define a set `Lₙ ⊆ Zₙ⁺` such that:
> * there is an efficient algorithm that on input `n` and `α ∈ Zₙ⁺`, determines if `α ∈ Lₙ`;
> * if `n` is prime, then `Lₙ = Zₙ*`;
> * if `n` is composite, `|Lₙ| ≤ c(n - 1)` for some constant `c < 1`.

The template this paragraph describes — a set `Lₙ ⊆ Zₙ⁺` with a decidable membership test together
with the prime and composite conditions — is already owned verbatim by the bundled structure
`Ch10.OneSidedPrimalityTest n c` (`Ch10.Remark_10_1_4_Test`), whose fields `L`, `hmem`, `c_lt_one`,
`c_nonneg`, `prime_L`, `composite_card` are exactly the source's conditions, and whose `passes` is
the `k`-round procedure. This file makes Definition 10.1.1 itself a labeled source-facing entry by
reading those conditions back in the source's order, and reuses the `Zₙ⁺` clauses owned by
`Ch10.Definition_10_1_1_Nonzero`. No competing root owner is introduced.
-/

public section

namespace Ch10

variable {n : ℕ} {c : ℝ}

/-- Definition 10.1.1 (1) (Shoup §10.2): the test set `Lₙ` lies in `Zₙ⁺`, i.e. every `a ∈ T.L` is a
non-zero residue modulo `n`. -/
theorem oneSidedPrimalityTest_L_subset_nonzero (T : OneSidedPrimalityTest n c) :
    T.L ⊆ millerRabinNonzero n :=
  T.hsub

/-- Definition 10.1.1 (2) (Shoup §10.2): membership in `Lₙ` is efficiently decidable, here as a
decidable membership predicate on `ZMod n`. -/
@[reducible] def oneSidedPrimalityTest_mem_decidable (T : OneSidedPrimalityTest n c) :
    DecidablePred (· ∈ T.L) :=
  T.hmem

/-- Specification of the stored decision procedure: the `def` above decides `a ∈ T.L` exactly as
the bundled test `T` does. -/
theorem oneSidedPrimalityTest_mem_decidable_apply (T : OneSidedPrimalityTest n c) (a : ZMod n) :
    (oneSidedPrimalityTest_mem_decidable T) a = (T.hmem : DecidablePred (· ∈ T.L)) a :=
  sorry

/-- Definition 10.1.1 (3) (Shoup §10.2): if `n` is prime then `Lₙ = Zₙ*`, i.e. a non-zero residue
`a` lies in `T.L` if and only if it is a unit of `ZMod n`. -/
theorem oneSidedPrimalityTest_prime_L (T : OneSidedPrimalityTest n c) (hn : n.Prime)
    (a : ZMod n) (ha : a ≠ 0) :
    (a ∈ T.L ↔ IsUnit a) :=
  sorry

/-- Definition 10.1.1 (4) (Shoup §10.2): if `n` is composite then `|Lₙ| ≤ c(n - 1)` for the
constant `c`. -/
theorem oneSidedPrimalityTest_composite_card (T : OneSidedPrimalityTest n c) (hn : ¬ n.Prime) :
    Nat.card T.L ≤ c * (n - 1) :=
  sorry

/-- Definition 10.1.1 (5) (Shoup §10.2): the constant `c` satisfies `0 ≤ c` and `c < 1`; it bounds
a failure probability and is strictly less than one. -/
theorem oneSidedPrimalityTest_c_bounds (T : OneSidedPrimalityTest n c) :
    0 ≤ c ∧ c < 1 :=
  sorry

/-- Definition 10.1.1, completeness direction: the three source conditions of Definition 10.1.1
(containment of a set `L` in `Zₙ⁺` with decidable membership, the prime case `Lₙ = Zₙ*`, and the
composite cardinality bound for some `c < 1` with `0 ≤ c`) are exactly the data of a
`OneSidedPrimalityTest n c`. -/
theorem oneSidedPrimalityTest_iff_exists (L : Set (ZMod n)) (hmem : DecidablePred (· ∈ L))
    (c : ℝ) (c_nonneg : 0 ≤ c) (c_lt_one : c < 1)
    (hsub : L ⊆ millerRabinNonzero n)
    (prime_L : n.Prime → ∀ a : ZMod n, a ≠ 0 → (a ∈ L ↔ IsUnit a))
    (composite_card : ¬ n.Prime → Nat.card L ≤ c * (n - 1)) :
    ∃ T : OneSidedPrimalityTest n c, T.L = L :=
  sorry

/-- A uniform program decides the accepted set in time polynomial in the input bit length. -/
@[expose] def EfficientOneSidedTestFamily (c : ℝ)
    (test : ∀ n : ℕ, 1 < n → OneSidedPrimalityTest n c) : Prop := by
  classical
  exact ∃ program : ANTLocal.IntRAM.Program, ∃ C d K : ℕ,
    0 < C ∧ 0 < K ∧ ∀ (n a : ℕ) (hn : 1 < n), 0 < a → a < n →
      ANTLocal.IntRAM.ComputesWithin program [(n : ℤ), (a : ℤ)]
        [if (a : ZMod n) ∈ (test n hn).L then 1 else 0] (K * (n.size : ℝ) ^ d) C d

end Ch10
