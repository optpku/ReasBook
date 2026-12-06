/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_5_2
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Exercise 11.5.3 (source Exercise 11.7, §11.2.5): first-repeat and loop-stop bounds

Source (Shoup, §11.2.5, *A space-efficient square-root time algorithm*, Exercise 11.7): with the
sequence `β₁, β₂, …` of Definition 11.5.2 (`β₁ := α` and `βᵢ := H(β_{i−1})` for `i > 1`) on the
subgroup `G ≤ Z_p^*` of order `q`, "Let `j` be the smallest index such that `βⱼ = β_k` for some
index `k < j`. Show that `j ≤ q + 1` and that the loop terminates with `i < j` (and in particular,
`i ≤ q`)."

Formalization map. The source's `β`-sequence is the reusable orbit `DiscreteLog.betaSequence H α`
(Definition 11.5.2), and the source's 1-indexed `βᵢ` is `DiscreteLog.source_beta H α i`. The two
source data are the first-repeat index `j` and the loop-stop index `i`:
`DiscreteLog.IsFirstRepeat H α j` records verbatim that `j` is the smallest index with `βⱼ = β_k`
for some earlier `k`, and `DiscreteLog.IsLoopStop H α i` records that `i` is the smallest index at
which the algorithm's termination test `βᵢ = β_{2i}` (`β = βᵢ` and `β' = β_{2i}`, per Exercise
11.5) succeeds. The subgroup order `q` is the canonical card `Fintype.card G` of the finite carrier.

The three independent source clauses are stated atomically: (1) `j ≤ q + 1`; (2) the loop stops
strictly before the first repeat, `i < j`; (3) the qualitative corollary `i ≤ q`. The pigeonhole
input for the first clause is recalled through the canonical `Function.minimalPeriod`/iterate API.

Statements only; every proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The source's first-repeat index `j` of Exercise 11.5.3: `βⱼ = β_k` for some `k < j`, and no
earlier index repeats. Written with the 1-indexed source view `DiscreteLog.source_beta` of
Definition 11.5.2, so `j` is literally the source's `j`. The clause `∀ m, 1 ≤ m → m < j → …`
records that `β₁, …, β_{j−1}` are pairwise distinct. -/
def IsFirstRepeat {G : Type u} (H : G → G) (α : G) (j : ℕ) : Prop :=
  1 ≤ j ∧ (∃ k, 1 ≤ k ∧ k < j ∧ source_beta H α j = source_beta H α k) ∧
    ∀ m, 1 ≤ m → m < j → ∀ k, 1 ≤ k → k < m → source_beta H α m ≠ source_beta H α k

/-- The source's loop-stop index `i` of Exercise 11.5.3: the smallest index at which the
algorithm leaves its main loop. By Exercise 11.5 the loop's two running values are `β = βᵢ` and
`β' = β_{2i}`, so the termination test `β = β'` is the equation `βᵢ = β_{2i}`; `i` is the least
`i ≥ 1` satisfying it. Written with the 1-indexed source view `DiscreteLog.source_beta`. -/
def IsLoopStop {G : Type u} (H : G → G) (α : G) (i : ℕ) : Prop :=
  1 ≤ i ∧ source_beta H α i = source_beta H α (2 * i) ∧
    ∀ m, 1 ≤ m → m < i → source_beta H α m ≠ source_beta H α (2 * m)

/-- Exercise 11.5.3 (1) (source Exercise 11.7, §11.2.5): the first repeat happens within the
pigeonhole bound, `j ≤ q + 1`. For the sequence `β₁, β₂, …` over the finite subgroup `G` of order
`q = Fintype.card G`, if `j` is the smallest index with `βⱼ = β_k` for some `k < j`, then
`j ≤ q + 1`: the `j − 1` pairwise-distinct values `β₁, …, β_{j−1}` must fit inside the `q`
elements of `G`. -/
theorem exercise_11_5_3_firstRepeat_le_card {G : Type u} [Fintype G] (H : G → G) (α : G) (j : ℕ)
    (hj : IsFirstRepeat H α j) : j ≤ Fintype.card G + 1 :=
  sorry

/-- Exercise 11.5.3 (2) (source Exercise 11.7, §11.2.5): the loop terminates strictly before the
first repeat, `i < j`. For the sequence `β₁, β₂, …` over the subgroup `G` of order `q`, if `j` is
the first-repeat index and `i` is the loop-stop index (`βᵢ = β_{2i}`, least such `i`), then
`i < j`. -/
theorem exercise_11_5_3_loopStop_lt_firstRepeat {G : Type u} (H : G → G) (α : G) (i j : ℕ)
    (hi : IsLoopStop H α i) (hj : IsFirstRepeat H α j) : i < j :=
  sorry

/-- Exercise 11.5.3 (3) (source Exercise 11.7, §11.2.5): the qualitative corollary `i ≤ q`. It is
the source's "in particular" refinement of `i < j` together with `j ≤ q + 1`: the loop-stop index
`i` never exceeds the order `q = Fintype.card G` of the subgroup. -/
theorem exercise_11_5_3_loopStop_le_card {G : Type u} [Fintype G] (H : G → G) (α : G) (i j : ℕ)
    (hi : IsLoopStop H α i) (hj : IsFirstRepeat H α j) : i ≤ Fintype.card G :=
  sorry

/- Source object anchors for Exercise 11.5.3: the reusable orbit owner and 1-indexed view of
Definition 11.5.2, the canonical cardinality of the subgroup carrier, and the pigeonhole/period
API recalling the finite-orbit repetition behind the bound. -/
#check @betaSequence
#check @source_beta
#check @Fintype.card
#check @Function.minimalPeriod
#check @Function.minimalPeriod_le_card
#check @Function.mem_periodicPts
#check @Function.exists_iterate_apply_eq_of_mem_periodicPts

theorem exercise_11_5_3_loopStops {G : Type u} [Fintype G] (H : G → G) (α : G) :
    ∃ i j : ℕ, IsLoopStop H α i ∧ IsFirstRepeat H α j ∧ i < j ∧ j ≤ Fintype.card G + 1 :=
  sorry

end DiscreteLog
