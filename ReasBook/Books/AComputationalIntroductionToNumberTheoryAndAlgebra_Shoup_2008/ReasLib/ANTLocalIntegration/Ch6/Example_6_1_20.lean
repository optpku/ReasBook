/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_1_20_Map
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_1_20_Tuple

/-!
# Example 6.1.20: the group `Map(I, G)` of functions with pointwise operation

Shoup, Example 6.1.20: for an abelian group `G`, the tuple `(a₁, …, a_k) ∈ G^{×k}` is identified
with the function `f : {1, …, k} → G` by `f(i) = a_i`; generalizing `{1, …, k}` to an arbitrary set
`I`, the set `Map(I, G)` of all functions `I → G` is a group under the pointwise operation
`(f + g)(i) := f(i) + g(i)`, with identity `i ↦ 0_G` and `(-f)(i) = -(f(i))`.

The reusable primitives — the transparent abbreviation `Ch6.Map` (definitionally `I → G`, so it
inherits mathlib's `Pi.addCommGroup`), its pointwise apply-laws, and the tuple/direct-product bridge
`Ch6.tupleEquiv` — live in the directly importable sibling modules `Ch6.Example_6_1_20_Map` and
`Ch6.Example_6_1_20_Tuple`. This file keeps the labeled source-facing entries as thin bridges to
those primitives, together with a `#check` block recording the canonical mathlib owners being
reused.
-/

public section

universe u v

namespace Ch6

/-- Example 6.1.20 (1): the source's `Map(I, G)` — the set of all functions `f : I → G` — is the
function object `Ch6.Map I G`, and it carries the pointwise abelian-group structure. The displayed
operation `(f + g)(i) := f(i) + g(i)` is the pointwise addition, whose laws are supplied by
mathlib's `Pi.addCommGroup` through the transparent abbreviation. -/
theorem map_isAbelianGroup {I : Type u} {G : Type v} [AddCommGroup G] :
    (∀ f g : Map I G, ∀ i : I, (f + g) i = f i + g i) ∧
      (∀ f : Map I G, ∀ i : I, (-f) i = -(f i)) :=
  sorry

/-- Example 6.1.20 (2): the source's identity element of `Map(I, G)` is the function that maps each
`i ∈ I` to `0_G`, i.e. the constant-zero map `fun _ ↦ 0`, matching the value-level law
`(0 : Ch6.Map I G) = fun _ ↦ 0`. -/
theorem map_identity_const {I : Type u} {G : Type v} [AddCommGroup G] :
    (0 : Map I G) = fun _ ↦ (0 : G) :=
  sorry

/-- Example 6.1.20 (3): the source's identification of a tuple `(a₁, …, a_k) ∈ G^{×k}` with the
function `f : {1, …, k} → G` given by `f(i) = a_i`, realized through the head/tail split of a
function: the tuple `(f 0, fun i ↦ f i.succ)` recovering `a₁ = f(1)` and the remaining entries. -/
theorem tuple_function_split (k : ℕ) (G : Type v) [AddCommGroup G] (f : Fin (k + 1) → G) :
    (tupleEquiv k G f).1 = f 0 ∧ (tupleEquiv k G f).2 = fun i : Fin k ↦ f i.succ :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Example 6.1.20: the pointwise abelian-group structure on
-- functions (so `AddCommGroup (Ch6.Map I G)` is found by inference), its pointwise apply-laws, the
-- finitary sum evaluation, and the shipped source-facing entries.
#check @Pi.addCommGroup
#check @Pi.add_apply
#check @Pi.neg_apply
#check @Finset.sum_apply
#check @Ch6.Map
#check @Ch6.map_isAbelianGroup
#check @Ch6.map_identity_const
#check @Ch6.tuple_function_split
