/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_4_1_SearchProblem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1_Splits
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_3_Carmichael

/-!
# The exponent-multiple factoring problem

Source (Shoup, §10.4, general case of the factoring/`φ` equivalence): "given any nonzero multiple
of the exponent of `Z*_n`, we can efficiently factor `n`."

This module owns the reusable primitives of that general case, shared by the equivalence of
Theorem 10.4.1 and its `λ(n)`-multiple form in Theorem 10.4.2:

* `Ch10.expMultipleFactorProblem n f`, the admissibility condition on `n` for the problem indexed
  by the nonzero multiple `f` of `λ(n) = Monoid.exponent (ZMod n)ˣ`;
* `Ch10.exponentMultipleFactorProblem f`, the search problem "factor `n`, given `f`", whose answers
  are split answers `(d, m, e)` carrying a nontrivial divisor `d` of `n` (the source's single split
  `n = d * (n / d)`) together with an unconstrained factorization and cofactor component; complete
  factorizations are assembled from split answers by `Ch10.factorizationReducibleOfSplit`;
* the companion specs and unfoldings of both.

The multiple `f` is an explicit parameter, so it stays a visible datum on the public surface.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- The source's admissibility condition on the instance `n` for the problem indexed by `f` in
§10.4's general case: `n ≥ 2` and `f` is a nonzero multiple of the exponent
`λ(n) = Monoid.exponent (ZMod n)ˣ` of the unit group `(ZMod n)ˣ`. Here `f` is an explicit
parameter, so the source's "given `n`, along with a nonzero multiple `f` of `λ(n)`" is a
first-class datum and not an existential witness. -/
def expMultipleFactorProblem (n f : ℕ) : Prop :=
  2 ≤ n ∧ Monoid.exponent (ZMod n)ˣ ≠ 0 ∧ Monoid.exponent (ZMod n)ˣ ∣ f ∧ f ≠ 0

/-- Companion spec for `Ch10.expMultipleFactorProblem`: the instance `n` is admissible for the
problem indexed by `f` exactly when `n ≥ 2`, the exponent `λ(n)` is nonzero, `λ(n) ∣ f`, and
`f ≠ 0`. -/
theorem expMultipleFactorProblem_spec (n f : ℕ) :
    expMultipleFactorProblem n f ↔
      2 ≤ n ∧ Monoid.exponent (ZMod n)ˣ ≠ 0 ∧ Monoid.exponent (ZMod n)ˣ ∣ f ∧ f ≠ 0 :=
  sorry

/-- The source's general-case factoring problem, indexed by the given multiple `f`: "given `n`,
along with a nonzero multiple `f` of `λ(n)`, factor `n`". Its instances are the `n` satisfying
`Ch10.expMultipleFactorProblem n f`, its answers are the split answers `(d, m, e)` carrying a
nontrivial divisor `d` of `n` (`Ch10.splits n d`, the source's single split `n = d * (n / d)`) and
the cofactor `e = n / d`; the factorization component `m` is not constrained by the answer
relation. The input length is the bit length `Nat.size n` of `n`, matching the chapter's
`Ch3.IsPolynomialTime` running-time measure. A single split answer is not the complete
factorization: §10.4's recursion (with its primality test) turns split answers into the complete
factorization `n.factorization`, as stated by `Ch10.factorizationReducibleOfSplit`. -/
def exponentMultipleFactorProblem (f : ℕ) : SearchProblem ℕ (ℕ × (ℕ →₀ ℕ) × ℕ) where
  isInstance := fun n ↦ expMultipleFactorProblem n f
  sol := fun n a ↦
    (fun d _ e ↦ splits n d ∧ e = n / d) a.1 (a.2.1 : ℕ →₀ ℕ) (a.2.2 : ℕ)
  len := fun n ↦ Nat.size n

/-- Companion spec for `Ch10.exponentMultipleFactorProblem f`: the instance predicate is exactly the
source's admissibility condition `Ch10.expMultipleFactorProblem n f`, the answers `(d, m, e)` are
exactly the split `Ch10.splits n d` together with its cofactor `e = n / d`, and the input length is
the bit length `Nat.size n`. -/
theorem exponentMultipleFactorProblem_spec (f n d : ℕ) (m : ℕ →₀ ℕ) (e : ℕ) :
    (exponentMultipleFactorProblem f).isInstance n ↔ expMultipleFactorProblem n f ∧
      ((exponentMultipleFactorProblem f).sol n (d, (m, e)) ↔ splits n d ∧ e = n / d) ∧
      (exponentMultipleFactorProblem f).len n = Nat.size n :=
  sorry

/-- Membership unfolding for `Ch10.exponentMultipleFactorProblem f`: the instance predicate holds on
`n` exactly when `Ch10.expMultipleFactorProblem n f` holds. -/
theorem mem_exponentMultipleFactorProblem_isInstance (f n : ℕ) :
    (exponentMultipleFactorProblem f).isInstance n ↔ expMultipleFactorProblem n f :=
  sorry

/-- The answer relation of `Ch10.exponentMultipleFactorProblem f` unfolds to the split-`n` predicate
together with the cofactor equation: `(d, m, e)` is a solution on the instance `n` exactly when
`Ch10.splits n d` and `e = n / d`. -/
theorem sol_exponentMultipleFactorProblem_iff (f n d : ℕ) (m : ℕ →₀ ℕ) (e : ℕ) :
    (exponentMultipleFactorProblem f).sol n (d, (m, e)) ↔ splits n d ∧ e = n / d :=
  sorry

end Ch10
