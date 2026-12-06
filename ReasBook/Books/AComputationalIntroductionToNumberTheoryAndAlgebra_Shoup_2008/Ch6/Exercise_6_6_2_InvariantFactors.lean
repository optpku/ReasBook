/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_6_2_InvariantFactors
public import Mathlib.Data.Nat.Factorization.Root

/-! # Invariant factors from prime exponents

For each prime, sort its positive exponents in ascending order, retaining repetitions.
Right-align the resulting lists and multiply the prime powers in each column.
-/

@[expose] public section

universe v

namespace Ch6

def invariantFactorPrimes {ι : Type v} [Fintype ι] (n : ι → ℕ) : Finset ℕ :=
  Finset.univ.sup fun i => (n i).factorization.support

noncomputable def invariantFactorValuations {ι : Type v} [Fintype ι] (n : ι → ℕ)
    (q : ℕ) : List ℕ :=
  ((Finset.univ.toList.map fun i => (n i).factorization q).filter (0 < ·)).mergeSort

/-- The last index of the nontrivial invariant factors, with one unit factor for the empty case. -/
noncomputable def invariantFactorLength {ι : Type v} [Fintype ι] (n : ι → ℕ) : ℕ :=
  ((invariantFactorPrimes n).sup fun q => (invariantFactorValuations n q).length) - 1

noncomputable def invariantFactor {ι : Type v} [Fintype ι] (n : ι → ℕ) (j : ℕ) : ℕ :=
  ∏ q ∈ invariantFactorPrimes n,
    let values := invariantFactorValuations n q
    let first := invariantFactorLength n + 1 - values.length
    q ^ (if first ≤ j then values[j - first]?.getD 0 else 0)

noncomputable def invariantFactors {ι : Type v} [Fintype ι] (n : ι → ℕ) :
    Fin (invariantFactorLength n + 1) → ℕ :=
  fun j => invariantFactor n j.val

theorem invariantFactors_apply {ι : Type v} [Fintype ι] (n : ι → ℕ)
    (j : Fin (invariantFactorLength n + 1)) :
    invariantFactors n j = invariantFactor n j.val :=
  rfl

theorem invariantFactors_length {ι : Type v} [Fintype ι] (n : ι → ℕ) :
    Fintype.card (Fin (invariantFactorLength n + 1)) = invariantFactorLength n + 1 :=
  Fintype.card_fin _

theorem invariantFactors_last {ι : Type v} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) :
    invariantFactors n (Fin.last (invariantFactorLength n)) = Finset.univ.lcm n :=
  sorry

theorem invariantFactors_product {ι : Type v} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) :
    ∏ j, invariantFactors n j = ∏ i, n i :=
  sorry

theorem invariantFactors_apply_cast {ι : Type v} [Fintype ι] (n : ι → ℕ) {t : ℕ}
    (ht : invariantFactorLength n = t) (j : Fin (t + 1)) :
    invariantFactors n (Fin.cast (by rw [ht]) j) = invariantFactor n j.val :=
  rfl

theorem invariantFactors_chain {ι : Type v} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    InvariantFactorChain (invariantFactors n) :=
  sorry

theorem invariantFactors_one_lt {ι : Type v} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (h : ∃ i, 1 < n i) :
    ∀ j, 1 < invariantFactors n j :=
  sorry

theorem invariantFactors_single_primePower {p e : ℕ} (hp : Nat.Prime p) (he : 0 < e) :
    invariantFactors (fun _ : PUnit => p ^ e) 0 = p ^ e :=
  sorry

theorem invariantFactors_empty :
    invariantFactors (fun _ : Empty => 1) 0 = 1 :=
  sorry

end Ch6
end
