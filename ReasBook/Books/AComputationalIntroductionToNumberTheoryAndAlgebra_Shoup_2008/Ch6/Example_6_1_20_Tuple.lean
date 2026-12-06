/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The tuple `G^{×k}` and its identification with `Map({1, …, k}, G)`

Shoup, Example 6.1.20: an element `(a₁, …, a_k)` of the direct power `G^{×k}` is identified with
the function `f : {1, …, k} → G` by `f(i) = a_i`.

Translation: the tuple `G^{×k}` is the function object `Fin k → G`, and the recursive structure of a
tuple — `G^{×(k+1)} = G × G^{×k}` — is the head/tail split realized by the additive equivalence
`tupleEquiv`, which sends `f : Fin (k+1) → G` to the pair `(f 0, fun i ↦ f i.succ)` with inverse
`Fin.cons`. Its value laws `tupleEquiv_apply_zero` and `tupleEquiv_apply_succ` expose the source's
`a₁ = f(1)` and the remaining entries `(a₂, …, a_{k+1})`. The finite component reading of pointwise
addition is `sum_apply`, via mathlib's `Finset.sum_apply`.

This module is a reusable foundation: later items that use the tuple/direct-product reading of `Map`
over a finite index set import it directly.
-/

public section

universe u v

namespace Ch6

/-- The source's identification of a tuple `G^{×(k+1)}` with a function on
`{1, …, k+1}`, realized as the additive equivalence encoding the recursion
`G^{×(k+1)} = G × G^{×k}`, sending `f` to `(f 0, fun i ↦ f i.succ)` with inverse `Fin.cons`. The
head and tail components are explicit data; the equivalence and additive laws are deferred to the
proof stage. -/
def tupleEquiv (k : ℕ) (G : Type u) [AddCommGroup G] :
    (Fin (k + 1) → G) ≃+ (G × (Fin k → G)) :=
  { toFun := fun f => (f 0, fun i => f i.succ)
    invFun := fun p => Fin.cons p.1 p.2
    left_inv := sorry
    right_inv := sorry
    map_add' := sorry }

/-- The value law of the tuple identification on the head component — a function
`f : Fin (k+1) → G` corresponds to the tuple whose first entry is `f 0`, the source's `a₁ = f(1)`. -/
theorem tupleEquiv_apply_zero (k : ℕ) (G : Type u) [AddCommGroup G] (f : Fin (k + 1) → G) :
    (tupleEquiv k G f).1 = f 0 :=
  sorry

/-- The value law of the tuple identification on the tail — the remaining entries of
the tuple are `fun i ↦ f i.succ`, the source's `(a₂, …, a_{k+1})`. -/
theorem tupleEquiv_apply_succ (k : ℕ) (G : Type u) [AddCommGroup G] (f : Fin (k + 1) → G) :
    (tupleEquiv k G f).2 = fun i : Fin k => f i.succ :=
  sorry

/-- The finite component reading of the pointwise operation — evaluating a finite
sum of functions `ι → G` (i.e. in `Map(ι, G)`) at an index is the sum of the evaluations, the
precise form of the source's "`(f + g)(i) = f(i) + g(i)` for all `i ∈ I`" over a finite index set,
via mathlib's `Finset.sum_apply`. -/
theorem sum_apply {ι : Type u} {G : Type v} [AddCommGroup G] (s : Finset ι)
    (g : ι → (ι → G)) (i : ι) :
    (∑ c ∈ s, g c) i = ∑ c ∈ s, g c i :=
  sorry

end Ch6

end
