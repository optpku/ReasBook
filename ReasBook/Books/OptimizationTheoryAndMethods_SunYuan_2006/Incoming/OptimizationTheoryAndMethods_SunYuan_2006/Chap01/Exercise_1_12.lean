/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.FiniteCombination

open scoped BigOperators

-- Semantic recall hits verified for this item: `convex_iff_add_mem` and `Convex.sum_mem`.

section Exercise112

universe u

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]
variable {S : Set E}

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_12.lean
Chapter01 Exercise 1.12: a set `S` is convex if and only if every finite convex combination
of points of `S` still belongs to `S`. This is the finite-family bridge to the canonical
`Convex` API.
-/
#check (_root_.ReasLib.Analysis.Convex.convex_iff_sum_smul_mem :
    Convex R S ↔
      ∀ (ι : Type u) [Fintype ι] (x : ι → E) (α : ι → R),
        (∀ i, x i ∈ S) →
          (∀ i, 0 ≤ α i) → (∑ i, α i) = 1 → ∑ i, α i • x i ∈ S)

end Exercise112
