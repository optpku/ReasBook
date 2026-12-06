/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5

/-!
# Deterministic poly-time reducibility and equivalence of computational problems

This module is the reusable foundation for `Ch11/Remark_11_6_6.lean` (source Remark 11.6.6, §11.3
"The Diffie–Hellman key establishment protocol"). The source introduces two complexity-theoretic
notions between computational problems:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 354.







A problem here is a `Prop`-valued decision predicate on an instance type together with the input
*length* function that measures the size of an instance, matching the source's "polynomial in the
input length". The genuinely data-bearing object is `Reduction A B len`: the source's deterministic
algorithm `R`, stored as the map `solve` sending a subroutine oracle for `B` (a `β → Bool` function
answering membership) and an `A`-instance to a `Bool` verdict, together with the algorithm's own
step count `steps` and the cost function `overhead : ℕ → ℕ` that bounds the running time of `R`
*excluding* the subroutine calls for `B`. The polynomial restriction on `R`'s own time is the
chapter's `Ch3.IsPolynomialTime` predicate applied to `overhead`, so the source's "running time of
`R` (not including the running time for the subroutine for `B`)" is the inequality
`steps oracle a ≤ overhead (len a)` — the subroutine's own cost is never charged to `R`.

The two source notions are exposed as `Prop`-valued relations `DeterministicPolyTimeReducible` and
`DeterministicPolyTimeEquivalent`, together with reflexivity/transitivity facts and an `Equivalence`
bundle for the equivalence relation. The reduction is reflexive (solve `A` from an oracle for `A`)
and transitive (compose the outer solver with the inner solver's oracle); the equivalence inherits
`Equivalence` from that. Every proof body is `:= sorry`; the data fields of `Reduction` are explicit
and depend on no deferred proof.
-/

public section

namespace Ch11

universe u v w

/-- The source's "problem `A`": a decision problem on an instance type `α`, whose positive
instances are the elements satisfying the `Prop`-valued predicate `A`, equipped with the input
*length* function `len : α → ℕ` measuring the size of an instance (the source's "input length").
This is the chapter's abstraction of a computational problem; a concrete problem such as the
Diffie–Hellman problem instantiates `α` with its instance encoding. -/
structure Problem (α : Type u) where
  /-- The `Prop`-valued decision predicate selecting the positive instances of the problem. -/
  isInstance : α → Prop
  /-- The input-length function, measuring the size of an instance. -/
  len : α → ℕ

/-- Companion constructor for `Problem` from the source's raw data: a decision predicate and an
input-length function. This is a visible meaningful `def` building the structure from real data; it
registers no instance. -/
def Problem.mkProblem {α : Type u} (p : α → Prop) (len : α → ℕ) : Problem α where
  isInstance := p
  len := len

/-- Definitional companion for `Problem.mkProblem`: the decision predicate of a packaged problem is
the packaged map, so downstream users unfold a concrete problem through this named lemma instead of
the record projection. -/
@[simp]
theorem Problem.mkProblem_isInstance {α : Type u} (p : α → Prop) (len : α → ℕ) (a : α) :
    (Problem.mkProblem p len).isInstance a = p a :=
  sorry

/-- The source's deterministic algorithm `R` reducing problem `A` to problem `B`: `solve` is the
deterministic procedure that, given a subroutine oracle `β → Bool` for `B` and an instance `a : α`,
returns a `Bool` verdict on `a`, and `solve_spec` states that whenever the oracle correctly decides
`B`, the verdict of `solve` is correct for `A`. The running time of `R` on `a` is the step count
`steps oracle a`, and the source's defining polynomial restriction (excluding the subroutine's own
time) is `cost_le`: `R`'s own steps are bounded by `overhead (len a)` for a cost function `overhead`
that is polynomial time in the sense of `Ch3.IsPolynomialTime`. -/
structure Reduction {α : Type u} {β : Type v} (A : α → Prop) (B : β → Prop) (len : α → ℕ) where
  /-- The deterministic algorithm `R`: a subroutine oracle for `B` and an `A`-instance yield a
  `Bool` verdict. Determinism is the fact that this is a single-valued function. -/
  solve : (β → Bool) → α → Bool
  /-- Correctness of `R`: when the subroutine oracle correctly decides `B`, `solve` decides `A`. -/
  solve_spec : ∀ (oracle : β → Bool), (∀ b : β, oracle b = true ↔ B b) → ∀ a : α,
    solve oracle a = true ↔ A a
  /-- The number of `R`'s own steps (excluding subroutine calls for `B`) on a given oracle and
  instance. -/
  steps : (β → Bool) → α → ℕ
  /-- The cost function bounding `R`'s own running time in terms of the input length. -/
  overhead : ℕ → ℕ
  /-- The source's polynomial restriction: `R`'s own running time is polynomial time. -/
  poly_overhead : Ch3.IsPolynomialTime overhead
  /-- The source's "running time of `R` (not including the running time for the subroutine for `B`)
  is polynomial in the input length": `R`'s own steps are bounded by `overhead (len a)`. -/
  cost_le : ∀ (oracle : β → Bool) (a : α), steps oracle a ≤ overhead (len a)

/-- Companion constructor for `Reduction`: build the source's deterministic algorithm `R` from its
raw data — a solver map, its correctness law against a correct `B`-oracle, a step count, a cost
function with its polynomial-time proof, and the cost bound. This is the visible meaningful `def`
that constructs the structure from real data; it registers no instance. -/
def Reduction.ofSolver {α : Type u} {β : Type v} {A : α → Prop} {B : β → Prop} {len : α → ℕ}
    (solve : (β → Bool) → α → Bool)
    (solve_spec : ∀ (oracle : β → Bool), (∀ b : β, oracle b = true ↔ B b) → ∀ a : α,
      solve oracle a = true ↔ A a)
    (steps : (β → Bool) → α → ℕ) (overhead : ℕ → ℕ)
    (poly_overhead : Ch3.IsPolynomialTime overhead)
    (cost_le : ∀ (oracle : β → Bool) (a : α), steps oracle a ≤ overhead (len a)) :
    Reduction A B len where
  solve := solve
  solve_spec := solve_spec
  steps := steps
  overhead := overhead
  poly_overhead := poly_overhead
  cost_le := cost_le

/-- Projection normal form: the cost function of a reduction is polynomial time in the sense of
`Ch3.IsPolynomialTime`, the source's clause that `R`'s own running time is polynomial in the input
length. -/
theorem Reduction.overhead_isPolynomialTime {α : Type u} {β : Type v} {A : α → Prop} {B : β → Prop}
    {len : α → ℕ} (R : Reduction A B len) : Ch3.IsPolynomialTime R.overhead :=
  sorry

/-- Projection normal form of `Reduction.cost_le`: the source's "running time of `R` (not including
the running time for the subroutine for `B`) is polynomial in the input length", read as the
concrete inequality `R.steps oracle a ≤ R.overhead (len a)`. -/
theorem Reduction.steps_le_overhead {α : Type u} {β : Type v} {A : α → Prop} {B : β → Prop}
    {len : α → ℕ} (R : Reduction A B len) (oracle : β → Bool) (a : α) :
    R.steps oracle a ≤ R.overhead (len a) :=
  sorry

/-- The running time of the reduction `R` on a subroutine oracle `oracle` and an instance `a`,
excluding the subroutine calls for `B`: `R`'s own step count `R.steps oracle a`. Stated as a named
projection so the bound on `R`'s own running time can be phrased without naming the underlying
field directly, mirroring `Reduction.steps_le_overhead`. -/
def Reduction.ownTime {α : Type u} {β : Type v} {A : α → Prop} {B : β → Prop} {len : α → ℕ}
    (R : Reduction A B len) (oracle : β → Bool) (a : α) : ℕ :=
  R.steps oracle a

/-- Projection normal form of `Reduction.cost_le` phrased through the named running-time projection
`Reduction.ownTime`: `R`'s own running time on `oracle` and `a` is bounded by `R.overhead (len a)`,
the source's clause that the running time of `R` (excluding the subroutine for `B`) is polynomial in
the input length. -/
theorem Reduction.ownTime_le_overhead {α : Type u} {β : Type v} {A : α → Prop} {B : β → Prop}
    {len : α → ℕ} (R : Reduction A B len) (oracle : β → Bool) (a : α) :
    Reduction.ownTime R oracle a ≤ R.overhead (len a) :=
  sorry

/-- Projection normal form of `Reduction.solve_spec`: a reduction `R` solves `A` whenever its
subroutine oracle correctly decides `B`, the correctness clause of the source's deterministic
algorithm. -/
theorem Reduction.solve_spec_apply {α : Type u} {β : Type v} {A : α → Prop} {B : β → Prop}
    {len : α → ℕ} (R : Reduction A B len) (oracle : β → Bool)
    (horacle : ∀ b : β, oracle b = true ↔ B b) (a : α) :
    R.solve oracle a = true ↔ A a :=
  sorry

/-- The source's first notion: problem `A` is *deterministic poly-time reducible* to problem `B`
if there exists a deterministic algorithm `R` solving `A` that makes calls to a subroutine for `B`
and whose own running time (excluding the subroutine for `B`) is polynomial in the input length.
Formalized as the existence of a `Reduction A B len`, whose fields carry `R`, its correctness, and
its polynomial running-time bound explicitly. -/
def DeterministicPolyTimeReducible {α : Type u} {β : Type v} (A : α → Prop) (B : β → Prop)
    (len : α → ℕ) : Prop :=
  Nonempty (Reduction A B len)

/-- The defining unfolding of `DeterministicPolyTimeReducible`: a deterministic poly-time reduction
exists exactly when some `Reduction A B len` does. This is the normal form downstream users rewrite
with instead of unfolding the definition. -/
theorem deterministicPolyTimeReducible_iff {α : Type u} {β : Type v} (A : α → Prop)
    (B : β → Prop) (len : α → ℕ) :
    DeterministicPolyTimeReducible A B len ↔ Nonempty (Reduction A B len) :=
  sorry

/-- Constructor bridge: an explicit reduction witness `R : Reduction A B len` yields the reduction
predicate `DeterministicPolyTimeReducible A B len`. This is the entry point for building reductions
from concrete algorithms. -/
theorem Reduction.toReducible {α : Type u} {β : Type v} {A : α → Prop} {B : β → Prop}
    {len : α → ℕ} (R : Reduction A B len) : DeterministicPolyTimeReducible A B len :=
  sorry

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 354.


 -/
def DeterministicPolyTimeEquivalent {α : Type u} {β : Type v} (A : α → Prop) (B : β → Prop)
    (lenA : α → ℕ) (lenB : β → ℕ) : Prop :=
  DeterministicPolyTimeReducible A B lenA ∧ DeterministicPolyTimeReducible B A lenB

/-- The defining unfolding of `DeterministicPolyTimeEquivalent`: the two reduction directions, both
exposed so that downstream users may consume one direction of the source's "`A` reducible to `B`
and `B` reducible to `A`" alone. -/
theorem deterministicPolyTimeEquivalent_iff {α : Type u} {β : Type v} (A : α → Prop)
    (B : β → Prop) (lenA : α → ℕ) (lenB : β → ℕ) :
    DeterministicPolyTimeEquivalent A B lenA lenB ↔
      DeterministicPolyTimeReducible A B lenA ∧ DeterministicPolyTimeReducible B A lenB :=
  sorry

/-- Direction projection: deterministic poly-time equivalence gives the reduction `A → B`. -/
theorem DeterministicPolyTimeEquivalent.reducible {α : Type u} {β : Type v} {A : α → Prop}
    {B : β → Prop} {lenA : α → ℕ} {lenB : β → ℕ}
    (h : DeterministicPolyTimeEquivalent A B lenA lenB) :
    DeterministicPolyTimeReducible A B lenA :=
  sorry

/-- Direction projection: deterministic poly-time equivalence gives the reduction `B → A`. -/
theorem DeterministicPolyTimeEquivalent.reducible_symm {α : Type u} {β : Type v} {A : α → Prop}
    {B : β → Prop} {lenA : α → ℕ} {lenB : β → ℕ}
    (h : DeterministicPolyTimeEquivalent A B lenA lenB) :
    DeterministicPolyTimeReducible B A lenB :=
  sorry

/-- The source's reduction is reflexive: `A` is deterministic poly-time reducible to itself, by the
algorithm that forwards its instance to the subroutine for `A`. -/
theorem deterministicPolyTimeReducible_refl {α : Type u} (A : α → Prop) (len : α → ℕ) :
    DeterministicPolyTimeReducible A A len :=
  sorry

/-- The source's reduction is transitive: composing a reduction `A → B` with a reduction `B → C`
yields a reduction `A → C`, the outer solver calling the inner solver as its subroutine for `B`
(the inner algorithm's own subroutine calls for `C` are the only subroutine time involved). -/
theorem deterministicPolyTimeReducible_trans {α : Type u} {β : Type v} {γ : Type w} {A : α → Prop}
    {B : β → Prop} {C : γ → Prop} {lenA : α → ℕ} {lenB : β → ℕ} {lenC : γ → ℕ} :
    DeterministicPolyTimeReducible A B lenA → DeterministicPolyTimeReducible B C lenB →
      DeterministicPolyTimeReducible A C lenA :=
  sorry

/-- Deterministic poly-time equivalence is reflexive: every problem is equivalent to itself. -/
theorem deterministicPolyTimeEquivalent_refl {α : Type u} (A : α → Prop) (len : α → ℕ) :
    DeterministicPolyTimeEquivalent A A len len :=
  sorry

/-- Deterministic poly-time equivalence is symmetric: if `A` is equivalent to `B` then `B` is
equivalent to `A`, by swapping the two reduction directions. -/
theorem deterministicPolyTimeEquivalent_symm {α : Type u} {β : Type v} {A : α → Prop}
    {B : β → Prop} {lenA : α → ℕ} {lenB : β → ℕ} :
    DeterministicPolyTimeEquivalent A B lenA lenB →
      DeterministicPolyTimeEquivalent B A lenB lenA :=
  sorry

/-- Deterministic poly-time equivalence is transitive, by chaining each direction through the
transitivity of reduction. -/
theorem deterministicPolyTimeEquivalent_trans {α : Type u} {β : Type v} {γ : Type w}
    {A : α → Prop} {B : β → Prop} {C : γ → Prop} {lenA : α → ℕ} {lenB : β → ℕ} {lenC : γ → ℕ} :
    DeterministicPolyTimeEquivalent A B lenA lenB →
      DeterministicPolyTimeEquivalent B C lenB lenC →
        DeterministicPolyTimeEquivalent A C lenA lenC :=
  sorry

/-- The relation `DeterministicPolyTimeEquivalent` on problems over a fixed instance type and length
function is an `Equivalence` relation, the chapter-level statement that the source's two notions
combine into a genuine equivalence, mirroring mathlib's `equivalence_of_manyOneEquiv`. -/
theorem equivalence_deterministicPolyTimeEquivalent {α : Type u} (len : α → ℕ) :
    Equivalence (fun A B : α → Prop => DeterministicPolyTimeEquivalent A B len len) :=
  sorry

end Ch11

end
