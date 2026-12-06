/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5

/-!
# Search problems and poly-time search reductions

Source (Shoup, §10.4, opening): the problems of factoring `n` and of computing `φ(n)` are
equivalent, in the sense that "given an efficient algorithm to solve one problem, we can
efficiently solve the other, and vice versa."

Both problems produce an observable answer — the complete factorization `n.factorization` of `n`,
respectively the value `φ(n)` — so they are *search* problems rather than decision problems:
`SearchProblem α β` carries a `Prop`-valued instance predicate, a `Prop`-valued answer relation
`sol : α → β → Prop`, and an input length `len`, with the answers themselves living in the data
type `β`.

A reduction `R : SearchReduction A B` follows the chapter's `Ch11.Reduction` convention that `A` is
reducible to `B` when an algorithm solving `A` may call a subroutine solving `B`. The two problems
share the instance type `α` but may have *different* answer types `β₁` (answers of `A`) and `β₂`
(answers of `B`): the oracle `R.solve` receives, for each instance `a`, a genuine answer of `B` on
`a` as an element of `β₂`, and returns an `Option β₁` answer of `A`. Its correctness law
`R.solve_spec` says that every answer of `R` is a genuine `A`-answer whenever the oracle answers
genuinely. Its own running time (not including the subroutine) is `R.runTime oracle a`, bounded by
the polynomial `R.overhead` at the source input length `A.len a`; `R.oracleLen` is the length
measure used for the subroutine's answers.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public
section

universe u v w v3

/-- A *search problem* on instance type `α` with answer type `β`: the positive instances satisfy
`isInstance`, the answers to `a` satisfy `sol a`, and `len a` is the input length (the source's
"size of the input"). Unlike a decision problem, the answers themselves are carried by `sol` and
observed in `β`. -/
structure SearchProblem (α : Type u) (β : Type v) where
  /-- The `Prop`-valued predicate selecting the positive instances of the problem. -/
  isInstance : α → Prop
  /-- The relation selecting the answers of the problem on a given instance. -/
  sol : α → β → Prop
  /-- The input-length function, measuring the size of an instance. -/
  len : α → ℕ

/-- Companion constructor `SearchProblem.ofRelation`: build a search problem from its raw data, an
instance predicate, an answer relation, and an input-length function. It registers no instance. -/
def SearchProblem.ofRelation {α : Type u} {β : Type v} (isInstance : α → Prop)
    (sol : α → β → Prop) (len : α → ℕ) : SearchProblem α β where
  isInstance := isInstance
  sol := sol
  len := len

/-- Companion spec of `SearchProblem.ofRelation`: the instance predicate, the answer relation, and
the input length of the built problem are exactly the supplied data. -/
theorem SearchProblem.ofRelation_spec {α : Type u} {β : Type v} (isInstance : α → Prop)
    (sol : α → β → Prop) (len : α → ℕ) (a : α) (b : β) :
    (SearchProblem.ofRelation isInstance sol len).isInstance a ↔ isInstance a ∧
      ((SearchProblem.ofRelation isInstance sol len).sol a b ↔ sol a b) ∧
      (SearchProblem.ofRelation isInstance sol len).len a = len a :=
  sorry

/-- A deterministic algorithm `R` reducing the search problem `A : SearchProblem α β₁` to the
search problem `B : SearchProblem α β₂`, in the source's sense: given a subroutine that computes
the answers of `B` on an instance (`oracle a` is an optional genuine `B`-answer), and an instance
`a` of `A`, `R.solve` returns an `Option β₁` answer of `A`. `R.solve_spec` states that the answers
of `R` are genuine `A`-answers provided the oracle answers `B` genuinely. Its own running time is
`R.runTime oracle a`, bounded by the polynomial `R.overhead` at the input length `A.len a`. -/
structure SearchReduction {α : Type u} {β₁ : Type v} {β₂ : Type w} (A : SearchProblem α β₁)
    (B : SearchProblem α β₂) where
  /-- The deterministic algorithm `R`: an oracle for `B` and an instance of `A` yield an optional
  answer of `A`. -/
  solve : (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) → α → Option β₁
  /-- Correctness of `R`: whenever the oracle returns a genuine `B`-answer and `R` returns a
  value, the value is a genuine `A`-answer. -/
  solve_spec : ∀ (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α) (b : β₁),
    solve oracle a = some b → A.sol a b
  /-- The number of elementary operations of `R` as a function of the oracle and the instance. -/
  runTime : ((a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) → α → ℕ
  /-- The cost bound of `R`, the source's "running time of `R` (not including the running time for
  the subroutine for `B`)", as a function of the source input length. -/
  overhead : ℕ → ℕ
  /-- The source's polynomial restriction: `R`'s own running time is polynomial time. -/
  poly_overhead : Ch3.IsPolynomialTime overhead
  /-- `R`'s own steps are bounded by `overhead` at the input length of `A`. -/
  cost_le : ∀ (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α),
    runTime oracle a ≤ overhead (A.len a)

namespace SearchReduction

/-- Companion constructor `SearchReduction.ofSolver`: build the source's deterministic algorithm
`R` from real solver data — the solver map, its correctness law against a genuine `B`-oracle, its
elementary-operation count, a cost function with its polynomial-time proof, and the cost bound. It
registers no instance. -/
def ofSolver {α : Type u} {β₁ : Type v} {β₂ : Type w} {A : SearchProblem α β₁}
    {B : SearchProblem α β₂}
    (solve : (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) → α → Option β₁)
    (solve_spec : ∀ (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α)
      (b : β₁), solve oracle a = some b → A.sol a b)
    (runTime : ((a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) → α → ℕ)
    (overhead : ℕ → ℕ) (poly : Ch3.IsPolynomialTime overhead)
    (cost_le : ∀ (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α),
      runTime oracle a ≤ overhead (A.len a)) : SearchReduction A B where
  solve := solve
  solve_spec := solve_spec
  runTime := runTime
  overhead := overhead
  poly_overhead := poly
  cost_le := cost_le

/-- Companion spec of `SearchReduction.ofSolver`: the built reduction has the supplied solver, and
its own running time is bounded by its overhead at the source input length. -/
theorem ofSolver_spec {α : Type u} {β₁ : Type v} {β₂ : Type w} {A : SearchProblem α β₁}
    {B : SearchProblem α β₂}
    (solve : (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) → α → Option β₁)
    (solve_spec : ∀ (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α)
      (b : β₁), solve oracle a = some b → A.sol a b)
    (runTime : ((a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) → α → ℕ)
    (overhead : ℕ → ℕ) (poly : Ch3.IsPolynomialTime overhead)
    (cost_le : ∀ (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α),
      runTime oracle a ≤ overhead (A.len a))
    (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α) :
    (ofSolver solve solve_spec runTime overhead poly cost_le).solve oracle a = solve oracle a ∧
      (ofSolver solve solve_spec runTime overhead poly cost_le).runTime oracle a ≤
        overhead (A.len a) :=
  sorry

/-- Projection normal form of `SearchReduction.cost_le`: the reduction's own running time is bounded
by its overhead at the input length of its source problem. -/
theorem cost_le_apply {α : Type u} {β₁ : Type v} {β₂ : Type w} {A : SearchProblem α β₁}
    {B : SearchProblem α β₂} (R : SearchReduction A B)
    (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α) :
    R.runTime oracle a ≤ R.overhead (A.len a) :=
  sorry

/-- Projection normal form of `SearchReduction.solve_spec`: a reduction returns only genuine
`A`-answers whenever its subroutine oracle returns genuine `B`-answers. -/
theorem solve_spec_apply {α : Type u} {β₁ : Type v} {β₂ : Type w} {A : SearchProblem α β₁}
    {B : SearchProblem α β₂} (R : SearchReduction A B)
    (oracle : (a : α) → Option (Subtype fun b : β₂ ↦ B.sol a b)) (a : α) (b : β₁)
    (h : R.solve oracle a = some b) : A.sol a b :=
  sorry

end SearchReduction

/-- The source's first notion for search problems: problem `A` is *deterministic poly-time
reducible* to problem `B` if there exists a deterministic algorithm `R` solving `A` from a
subroutine for `B` and whose own running time (excluding the subroutine for `B`) is polynomial in
the input length. Formalized as the existence of a `SearchReduction A B`. -/
def SearchReducible {α : Type u} {β₁ : Type v} {β₂ : Type w} (A : SearchProblem α β₁)
    (B : SearchProblem α β₂) : Prop :=
  Nonempty (SearchReduction A B)

/-- Defining unfolding of `SearchReducible`: a reduction exists exactly when some
`SearchReduction A B` does. This is the normal form downstream users rewrite with instead of
unfolding the definition. -/
theorem searchReducible_iff {α : Type u} {β₁ : Type v} {β₂ : Type w} (A : SearchProblem α β₁)
    (B : SearchProblem α β₂) :
    SearchReducible A B ↔ Nonempty (SearchReduction A B) :=
  sorry

/-- Constructor bridge: an explicit reduction witness `R : SearchReduction A B` yields the
reduction predicate `SearchReducible A B`. -/
theorem SearchReduction.toReducible {α : Type u} {β₁ : Type v} {β₂ : Type w}
    {A : SearchProblem α β₁} {B : SearchProblem α β₂} (R : SearchReduction A B) :
    SearchReducible A B :=
  sorry

/-- Reducibility is reflexive: every search problem is reducible to itself by forwarding the
instance to the subroutine and returning its answer. -/
theorem SearchReducible.refl {α : Type u} {β : Type v} (A : SearchProblem α β) :
    SearchReducible A A :=
  sorry

/-- Reducibility is transitive: composing `A → B` with `B → C` yields `A → C` by running the
outer solver with the inner solver as its oracle for `B`. -/
theorem SearchReducible.trans {α : Type u} {β₁ : Type v} {β₂ : Type w} {β₃ : Type v3}
    {A : SearchProblem α β₁} {B : SearchProblem α β₂} {C : SearchProblem α β₃} :
    SearchReducible A B → SearchReducible B C → SearchReducible A C :=
  sorry

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 354.

 -/
def SearchPolyTimeEquivalent {α : Type u} {β₁ : Type v} {β₂ : Type w} (A : SearchProblem α β₁)
    (B : SearchProblem α β₂) : Prop :=
  SearchReducible A B ∧ SearchReducible B A

/-- The defining unfolding of `SearchPolyTimeEquivalent`: the two reduction directions, exposed so
that downstream users may consume one direction of the source's equivalence alone. -/
theorem searchPolyTimeEquivalent_iff {α : Type u} {β₁ : Type v} {β₂ : Type w}
    (A : SearchProblem α β₁) (B : SearchProblem α β₂) :
    SearchPolyTimeEquivalent A B ↔ SearchReducible A B ∧ SearchReducible B A :=
  sorry

/-- Direction projection: search poly-time equivalence gives the reduction `A → B`. -/
theorem SearchPolyTimeEquivalent.reducible {α : Type u} {β₁ : Type v} {β₂ : Type w}
    {A : SearchProblem α β₁} {B : SearchProblem α β₂} (h : SearchPolyTimeEquivalent A B) :
    SearchReducible A B :=
  sorry

/-- Direction projection: search poly-time equivalence gives the reduction `B → A`. -/
theorem SearchPolyTimeEquivalent.reducible_symm {α : Type u} {β₁ : Type v} {β₂ : Type w}
    {A : SearchProblem α β₁} {B : SearchProblem α β₂} (h : SearchPolyTimeEquivalent A B) :
    SearchReducible B A :=
  sorry

/-- Search poly-time equivalence is symmetric: swapping the two reduction directions. -/
theorem SearchPolyTimeEquivalent.symm {α : Type u} {β₁ : Type v} {β₂ : Type w}
    {A : SearchProblem α β₁} {B : SearchProblem α β₂} (h : SearchPolyTimeEquivalent A B) :
    SearchPolyTimeEquivalent B A :=
  sorry

end
