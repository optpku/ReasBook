/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1_WellBehaved
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_17_ProductCost
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Size

/-!
# Balanced product trees and their exact running time

This module is the reusable foundation for `Ch3/Exercise_3_9_7.lean` (source Exercise 3.46, §3.5
"Faster integer arithmetic"). The source asks, for a family `n 0, …, n (k - 1)` with every factor
`n i > 1` (the task of Exercise 3.9.17, source Exercise 3.26), for an algorithm computing the
product `n := ∏ i < k, n i` in time `O (M (len n) * len k)`, where `M` is the well-behaved
multiplication cost of Definition 3.9.1 and `len` is the bit length `Nat.size`.

The hint "divide and conquer" is made concrete here: `productTree n k` is the balanced binary
multiplication tree over the index range `0, …, k - 1`, splitting that range at its midpoint
`k / 2`, recursing on both halves, and multiplying the two half-products at the root. The value of
a subtree is the product of the factors in its range, and `productTree n 0 k` computes
`Nat.productOfInts n k`, the product owner of Exercise 3.9.17.

The observable data are the number of multiplications `productTreeMulCount` and the exact step count
`productTreeSteps`. The step count uses the binary multiplication model of §3.5: an internal node
multiplying half-products `a` and `b` is charged `⌈M (max (len a) (len b))⌉` steps, matching the
source's assumption that two integers of length at most `ℓ` can be multiplied in time `M ℓ` (leaves
cost nothing, being multiplication by `1`). These are deterministic `ℕ`-valued data.

The exact recurrence `productTreeSteps_eq` exposes the two half-recursions and the binary
multiplication at the root, `productTreeMulCount_eq` records that the tree performs `k - 1`
multiplications, and `productTreeSteps_le_mul_size` states the source's bound
`O (M (len n) * len k)` in its fixed-input form, with `len = Nat.size` and `n = ∏ i < k, n i`. The
labeled source-facing entry lives in `Ch3/Exercise_3_9_7.lean`.
-/

public section

open Finset Filter Asymptotics

namespace Nat

/-- A balanced product tree over the index range `lo, …, hi - 1`. A range with at most one index
is a leaf; a larger range is split at its midpoint `(lo + hi) / 2` into two half trees together
with the multiplication of their values. -/
inductive ProductTree (n : ℕ → ℕ) : ℕ → ℕ → Type where
  /-- A range with at most one index: the empty product `1` or the single factor `n lo`. -/
  | leaf (lo hi : ℕ) (h : hi ≤ lo + 1) : ProductTree n lo hi
  /-- A range with at least two indices: both half trees and the root multiplication. The children
  occupy `lo, …, mid - 1` and `mid, …, hi - 1` for `mid = (lo + hi) / 2`, so that at the root
  `productTree n k` the split point is exactly `k / 2`. -/
  | node (lo hi : ℕ) (h : lo + 2 ≤ hi)
      (left : ProductTree n lo ((lo + hi) / 2))
      (right : ProductTree n ((lo + hi) / 2) hi) : ProductTree n lo hi

/-- The balanced divide-and-conquer product tree over an arbitrary index range `lo, …, hi - 1`:
a range with at most one index is a leaf, and every larger range is split at its midpoint
`(lo + hi) / 2` into two half trees. -/
def ProductTree.over (n : ℕ → ℕ) (lo hi : ℕ) : ProductTree n lo hi :=
  if h : lo + 2 ≤ hi then
    .node lo hi h (over n lo ((lo + hi) / 2)) (over n ((lo + hi) / 2) hi)
  else
    .leaf lo hi (by omega)
termination_by hi - lo
decreasing_by all_goals omega

/-- The balanced divide-and-conquer product tree over the first `k` indices: the source's
divide-and-conquer algorithm splitting the index range at its midpoint. -/
def productTree (n : ℕ → ℕ) (k : ℕ) : ProductTree n 0 k :=
  ProductTree.over n 0 k

/-- The value of a product tree over the index range `lo, …, hi - 1` is the product of the
factors in that range. A leaf covers at most one index, so its value is `1` (empty range) or
`n lo`; an internal node splits the range at its midpoint and multiplies the two half values. -/
def ProductTree.value (n : ℕ → ℕ) (lo hi : ℕ) : ProductTree n lo hi → ℕ
  | .leaf lo hi _ => if hi ≤ lo then 1 else n lo
  | .node lo hi _ left right =>
      left.value n lo ((lo + hi) / 2) * right.value n ((lo + hi) / 2) hi

/-- The explicitly stored root value of the product tree for the first `k` factors: the computed
product of `n 0, …, n (k - 1)`. -/
def productTreeValue (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  (productTree n k).value n 0 k

/-- The number of binary multiplications performed by a product tree: every internal node
contributes its root multiplication plus those of both halves. -/
def ProductTree.mulCount {n : ℕ → ℕ} : {lo hi : ℕ} → ProductTree n lo hi → ℕ
  | _, _, .leaf _ _ _ => 0
  | _, _, .node _ _ _ left right => left.mulCount + right.mulCount + 1

/-- The number of multiplications performed by the balanced divide-and-conquer product of the first
`k` factors. -/
def productTreeMulCount (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  ProductTree.mulCount (productTree n k)

/-- The exact step count of a product tree with binary multiplication cost `M`: every internal node
is charged `⌈M (max (Nat.size a) (Nat.size b))⌉` steps, where `a` and `b` are the values of the two
half-products being multiplied, and every leaf costs nothing. This is the §3.5 model in which
multiplying two integers of length at most `ℓ` costs `M ℓ`. -/
noncomputable def ProductTree.steps (M : ℕ → ℝ) (n : ℕ → ℕ) {lo hi : ℕ} :
    ProductTree n lo hi → ℕ
  | .leaf _ _ _ => 0
  | .node lo hi _ left right =>
      left.steps M n + right.steps M n +
        Nat.ceil
          (M (max (Nat.size (left.value n lo ((lo + hi) / 2)))
            (Nat.size (right.value n ((lo + hi) / 2) hi))))

/-- The exact step count of the balanced divide-and-conquer product of the first `k` factors with
binary multiplication cost `M`. -/
noncomputable def productTreeSteps (M : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  (productTree n k).steps M n

/-- The value of a product tree over `lo, …, hi - 1` is the product of the factors in that range:
`ProductTree.value n lo hi t = ∏ a ∈ range (hi - lo), n (lo + a)`. -/
def ProductTree.isIdeal (n : ℕ → ℕ) (lo hi : ℕ) (t : ProductTree n lo hi) : Prop :=
  t.value n lo hi = ∏ a ∈ range (hi - lo), n (lo + a)

/-- The root value of the balanced product tree is the product `Nat.productOfInts n k` of the
family over the first `k` indices. -/
theorem productTreeValue_eq (n : ℕ → ℕ) (k : ℕ) :
    productTreeValue n k = productOfInts n k :=
  sorry

/-- The balanced product tree `productTree n k` computes the product over its whole index range. -/
theorem productTree_isIdeal (n : ℕ → ℕ) (k : ℕ) :
    ProductTree.isIdeal n 0 k (productTree n k) :=
  sorry

/-- The exact step count unfolds at an internal node: the two half-recursions performed on the
left and right halves of the index range, plus one binary multiplication of the two half-products
`∏ i < k / 2, n i` and `∏ i < k - k / 2, n (k / 2 + i)`, charged at the larger of their lengths. -/
theorem productTreeSteps_eq (M : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) (hk : 1 < k) :
    productTreeSteps M n k =
      productTreeSteps M n (k / 2) + productTreeSteps M n (k - k / 2) +
        Nat.ceil
          (M (max (Nat.size (∏ i ∈ range (k / 2), n i))
            (Nat.size (∏ i ∈ range (k - k / 2), n (k / 2 + i))))) :=
  sorry

/-- A family of at most one factor is a leaf of the product tree: there are no multiplications and
hence no steps. -/
theorem productTreeSteps_le_one (M : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) (hk : k ≤ 1) :
    productTreeSteps M n k = 0 :=
  sorry

/-- The balanced tree performs one multiplication per internal node and nothing at the leaves, so
its multiplication count is the number of splits of the index range `0, …, k - 1`, namely `k - 1`. -/
theorem productTreeMulCount_eq (n : ℕ → ℕ) (k : ℕ) :
    productTreeMulCount n k = k - 1 :=
  sorry

/-- Under the family hypothesis `n i > 1` the product of the first `k` factors is at least `k + 1`,
so it is positive. -/
theorem productOfInts_ge_succ (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    k + 1 ≤ productOfInts n k :=
  sorry

/-- The result length of the product is positive under the family hypothesis, so the cost function
`M` of §3.5 is evaluated only on positive lengths. -/
theorem productOfInts_size_pos (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    0 < Nat.size (productOfInts n k) :=
  sorry

/-- Every charged operand length occurring in the exact step count is bounded by the result length
`len (∏ i < k, n i)` under the family hypothesis: each half-product divides the root product, and
`M` is monotone in the sense that for `a ≤ b` and `c ≤ b` the charge `M (max a c)` is bounded by
`M b` up to the fixed factor `γ`. -/
theorem productTreeSteps_le_gamma_mul_length (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) (n : ℕ → ℕ) (k : ℕ)
    (hn : ∀ i, i < k → 1 < n i) :
    ∃ γ : ℝ, 1 ≤ γ ∧
      (productTreeSteps M n k : ℝ) ≤
        γ * (Nat.ceil (M (Nat.size (productOfInts n k))) *
          (Nat.size (productOfInts n k) : ℝ)) :=
  sorry

/-- The source's bound `O (M (len n) * len k)` for Exercise 3.46 in family-uniform form: for a fixed
multiplication cost `M` there is a constant `C > 0`, independent of the factor family `n` and of the
index count `k`, with `productTreeSteps M n k ≤ C * M (len (∏ i < k, n i)) * len k` for
every family of factors `n i > 1`. -/
theorem exists_le_mul_size (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ → ℕ) (k : ℕ), 1 ≤ k → (∀ i, i < k → 1 < n i) →
      (productTreeSteps M n k : ℝ) ≤
        C * M (Nat.size (productOfInts n k)) * (Nat.size k : ℝ) :=
  sorry

/-- The family-uniform bound instantiated at a single family: for a fixed well-behaved cost `M`, a
family `n` and a positive index count `k` with all factors `n i > 1`, the exact step count is at
most `C * M (len (∏ i < k, n i)) * len k` for the constant `C` of `exists_le_mul_size M hM`. -/
theorem productTreeSteps_le_const_mul_size (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) (n : ℕ → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hn : ∀ i, i < k → 1 < n i) :
    ∃ C : ℝ, 0 < C ∧
      (productTreeSteps M n k : ℝ) ≤
        C * M (Nat.size (productOfInts n k)) * (Nat.size k : ℝ) :=
  sorry

end Nat

end
