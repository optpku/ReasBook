/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_6_Reducibility
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_1_Parameters

/-!
# Parameter-preserving deterministic reductions (foundation for Exercise 11.6.4, §11.3)

Source (Shoup, Exercise 11.10 / §11.3 *The Diffie–Hellman key establishment protocol*): the
exercise asks that the four problems on the subgroup `G = ⟨γ⟩` of order `q` be deterministic
poly-time equivalent, and adds the requirement

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 354.




The chapter's `Ch11.Reduction A B len` stores the algorithm, its correctness law and its own
polynomial running-time bound, but records nothing about the *instance parameters* carried by
instances. This module owns that missing piece.

Every instance of every problem carries a `DiscreteLog.DiffieHellmanParameters G` bundle, which is
the source's triple `(p, q, γ)` together with the order equation `orderOf γ = q`. A
`FixedParametersReduction` between problem predicates `A` and `B` is an algorithm that

* reads the fixed bundle of an input instance,
* `subroutineInstance` hands the `B`-subroutine an instance whose fixed bundle is `f (readout x)`
  for `f` the identity on bundles, and
* `postprocess` finishes deterministically on the subroutine's answer,

and the law `paramsPreserved` requires the bundle `B` reads from `subroutineInstance x` to have
exactly the same prime `p`, the same prime `q` and the same generator `γ` as the bundle of `x`.
Thus the preservation law constrains real generator data, not a placeholder parameter function:
a reduction that switched the generator would violate it. The theorem `data_preserved` derives all
three components of the source's triple from this law.

`FixedParametersEquivalence` packages the two directions as explicit data, and
`FixedParametersEquivalent` is the proposition that such an equivalence exists. Statements only;
every `Prop`-valued obligation is deferred with `:= sorry`.
-/

public section

namespace Ch11

open DiscreteLog

universe u v

/-- A deterministic poly-time reduction `A → B` preserving the fixed data `(p, q, γ)` of the source
item. `A`/`B` are the decision predicates, `params` reads the fixed bundle of an instance, and the
algorithm queries the `B`-subroutine on `subroutineInstance x` and reports
`postprocess` of the answer. The field `paramsPreserved` is the exercise's requirement that the
instance handed to the subroutine carry the same `p`, the same `q` and the same generator `γ`. Data
fields are explicit; the correctness, polynomiality and preservation laws are `Prop`-valued. -/
structure FixedParametersReduction {G : Type u} [CommGroup G] {α : Type v} {β : Type v}
    (A : α → Prop) (B : β → Prop) (len : α → ℕ) (lenB : β → ℕ)
    (paramsA : α → DiffieHellmanParameters G) (paramsB : β → DiffieHellmanParameters G) where
  /-- The fixed data `(p, q, γ)` read from an instance of `A`. -/
  readout : α → DiffieHellmanParameters G
  /-- The bundle map applied to the input's fixed data before it is handed to the subroutine. -/
  fixed : DiffieHellmanParameters G → DiffieHellmanParameters G
  /-- `readout` is the instance's own fixed data. -/
  readout_eq : readout = paramsA
  /-- The instance of the reduced problem that the algorithm hands to the `B`-subroutine. -/
  subroutineInstance : α → β
  /-- The subroutine receives the bundle map `fixed` applied to the input's fixed data. -/
  subroutineParams : ∀ x : α, paramsB (subroutineInstance x) = fixed (readout x)
  /-- The deterministic finishing computation applied to the subroutine's answer. -/
  postprocess : (β → Bool) → Bool
  /-- The exercise's parameter preservation `(p, q, γ)`: all three components are passed on. -/
  paramsPreserved : ∀ x : α,
    (paramsB (subroutineInstance x)).p = (paramsA x).p ∧
      (paramsB (subroutineInstance x)).q = (paramsA x).q ∧
      (paramsB (subroutineInstance x)).generator = (paramsA x).generator
  /-- Correctness: against a correct oracle for `B`, the algorithm decides `A`. -/
  solve_spec : ∀ (oracle : β → Bool), (∀ y : β, oracle y = true ↔ B y) → ∀ x : α,
    postprocess (fun _ ↦ oracle (subroutineInstance x)) = true ↔ A x
  /-- The number of the algorithm's own steps (excluding subroutine calls). -/
  steps : (β → Bool) → α → ℕ
  /-- The cost function bounding the algorithm's own running time in terms of input length. -/
  overhead : ℕ → ℕ
  /-- The algorithm's own running time is polynomial time. -/
  poly_overhead : Ch3.IsPolynomialTime overhead
  /-- The algorithm's own steps are bounded by `overhead` at the input length. -/
  cost_le : ∀ (oracle : β → Bool) (x : α), steps oracle x ≤ overhead (len x)

namespace FixedParametersReduction

variable {G : Type u} [CommGroup G] {α : Type v} {β : Type v} {A : α → Prop} {B : β → Prop}
  {lenB : β → ℕ} {len : α → ℕ} {paramsA : α → DiffieHellmanParameters G}
  {paramsB : β → DiffieHellmanParameters G}

/-- Companion constructor for `FixedParametersReduction` from the source's raw data: the
subroutine-instance map, its parameter law, the finishing computation, the preservation law, the
correctness law, the step count and a polynomial overhead bound. It registers no instance. -/
def ofSolver (fixed : DiffieHellmanParameters G → DiffieHellmanParameters G)
    (subroutineInstance : α → β)
    (subroutineParams : ∀ x : α, paramsB (subroutineInstance x) = fixed (paramsA x))
    (paramsPreserved : ∀ x : α,
      (paramsB (subroutineInstance x)).p = (paramsA x).p ∧
        (paramsB (subroutineInstance x)).q = (paramsA x).q ∧
        (paramsB (subroutineInstance x)).generator = (paramsA x).generator)
    (postprocess : (β → Bool) → Bool)
    (solve_spec : ∀ (oracle : β → Bool), (∀ y : β, oracle y = true ↔ B y) → ∀ x : α,
      postprocess (fun _ ↦ oracle (subroutineInstance x)) = true ↔ A x)
    (steps : (β → Bool) → α → ℕ) (overhead : ℕ → ℕ)
    (poly_overhead : Ch3.IsPolynomialTime overhead)
    (cost_le : ∀ (oracle : β → Bool) (x : α), steps oracle x ≤ overhead (len x)) :
    FixedParametersReduction A B len lenB paramsA paramsB where
  readout := paramsA
  fixed := fixed
  readout_eq := rfl
  subroutineInstance := subroutineInstance
  subroutineParams := subroutineParams
  postprocess := postprocess
  paramsPreserved := paramsPreserved
  solve_spec := solve_spec
  steps := steps
  overhead := overhead
  poly_overhead := poly_overhead
  cost_le := cost_le

/-- The parameter-preservation law of the exercise, at the level of the fixed bundles: the
subroutine instance of `x` carries the same `p`, `q` and `γ` as `x`. -/
theorem params_preserved (R : FixedParametersReduction A B len lenB paramsA paramsB) (x : α) :
    paramsB (R.subroutineInstance x) = R.fixed (paramsA x) ∧
      (paramsB (R.subroutineInstance x)).p = (paramsA x).p ∧
      (paramsB (R.subroutineInstance x)).q = (paramsA x).q ∧
      (paramsB (R.subroutineInstance x)).generator = (paramsA x).generator :=
  sorry

/-- The chapter's `Ch11.Reduction` underlying a parameter-preserving reduction: it queries the
oracle on `subroutineInstance x` and applies `postprocess`. -/
def toReduction (R : FixedParametersReduction A B len lenB paramsA paramsB) :
    Ch11.Reduction A B len where
  solve := fun oracle x => R.postprocess (fun _ ↦ oracle (R.subroutineInstance x))
  solve_spec := R.solve_spec
  steps := R.steps
  overhead := R.overhead
  poly_overhead := R.poly_overhead
  cost_le := R.cost_le

/-- `toReduction` preserves the algorithm: the chapter reduction queries the subroutine on
`subroutineInstance x` and applies `postprocess`. -/
theorem toReduction_solve (R : FixedParametersReduction A B len lenB paramsA paramsB)
    (oracle : β → Bool) (x : α) :
    R.toReduction.solve oracle x =
      R.postprocess (fun _ ↦ oracle (R.subroutineInstance x)) :=
  sorry

/-- A parameter-preserving reduction is a deterministic poly-time reduction in the sense of the
chapter, so it can be used wherever `Ch11.DeterministicPolyTimeReducible` is expected. -/
theorem reducible (R : FixedParametersReduction A B len lenB paramsA paramsB) :
    Ch11.DeterministicPolyTimeReducible A B len :=
  sorry

/-- The exercise's `(p, q, γ)` preservation, componentwise: the fixed data of the instance handed
to the subroutine agrees with that of the input in all three components. All three equations are
derived from the single preservation field of the reduction; no generator law is assumed. -/
theorem data_preserved (R : FixedParametersReduction A B len lenB paramsA paramsB) (x : α) :
    (paramsB (R.subroutineInstance x)).p = (paramsA x).p ∧
      (paramsB (R.subroutineInstance x)).q = (paramsA x).q ∧
      (paramsB (R.subroutineInstance x)).generator = (paramsA x).generator :=
  sorry

/-- The generator component of the preservation law, exposed for readers that only need `γ`. -/
theorem generator_preserved (R : FixedParametersReduction A B len lenB paramsA paramsB) (x : α) :
    (paramsB (R.subroutineInstance x)).generator = (paramsA x).generator :=
  sorry

end FixedParametersReduction

/-- The data of a parameter-preserving equivalence `A ≡ B` with fixed `(p, q, γ)`: a pair of
`FixedParametersReduction` values, one in each direction. This is explicit data (not a `Nonempty`
existence claim), so downstream users can read off both algorithms. -/
structure FixedParametersEquivalence {G : Type u} [CommGroup G] {α : Type v} {β : Type v}
    (A : α → Prop) (B : β → Prop) (lenA : α → ℕ) (lenB : β → ℕ)
    (paramsA : α → DiffieHellmanParameters G) (paramsB : β → DiffieHellmanParameters G) where
  /-- The reduction `A → B`. -/
  forward : FixedParametersReduction A B lenA lenB paramsA paramsB
  /-- The reduction `B → A`. -/
  backward : FixedParametersReduction B A lenB lenA paramsB paramsA

namespace FixedParametersEquivalence

variable {G : Type u} [CommGroup G] {α : Type v} {β : Type v} {A : α → Prop} {B : β → Prop}
  {lenA : α → ℕ} {lenB : β → ℕ} {paramsA : α → DiffieHellmanParameters G}
  {paramsB : β → DiffieHellmanParameters G}

/-- Companion constructor for `FixedParametersEquivalence` from the two explicit
parameter-preserving reductions. -/
def ofReductions (forward : FixedParametersReduction A B lenA lenB paramsA paramsB)
    (backward : FixedParametersReduction B A lenB lenA paramsB paramsA) :
    FixedParametersEquivalence A B lenA lenB paramsA paramsB where
  forward := forward
  backward := backward

/-- The forward direction preserves the fixed data `(p, q, γ)`. -/
theorem forward_params_preserved (E : FixedParametersEquivalence A B lenA lenB paramsA paramsB)
    (x : α) :
    (paramsB (E.forward.subroutineInstance x)).p = (paramsA x).p ∧
      (paramsB (E.forward.subroutineInstance x)).q = (paramsA x).q ∧
      (paramsB (E.forward.subroutineInstance x)).generator = (paramsA x).generator :=
  sorry

/-- The backward direction preserves the fixed data `(p, q, γ)`. -/
theorem backward_params_preserved (E : FixedParametersEquivalence A B lenA lenB paramsA paramsB)
    (y : β) :
    (paramsA (E.backward.subroutineInstance y)).p = (paramsB y).p ∧
      (paramsA (E.backward.subroutineInstance y)).q = (paramsB y).q ∧
      (paramsA (E.backward.subroutineInstance y)).generator = (paramsB y).generator :=
  sorry

/-- The equivalence gives the chapter's `DeterministicPolyTimeEquivalent`. -/
theorem deterministicPolyTimeEquivalent
    (E : FixedParametersEquivalence A B lenA lenB paramsA paramsB) :
    Ch11.DeterministicPolyTimeEquivalent A B lenA lenB :=
  sorry

end FixedParametersEquivalence

/-- The proposition `A ≡ B` with fixed `(p, q, γ)`: there are parameter-preserving reductions in
both directions. The reductions themselves are exposed by `FixedParametersEquivalence`; the
companion theorems of `Exercise_11_6_4` produce these values. -/
def FixedParametersEquivalent {G : Type u} [CommGroup G] {α : Type v} {β : Type v}
    (A : α → Prop) (B : β → Prop) (lenA : α → ℕ) (lenB : β → ℕ)
    (paramsA : α → DiffieHellmanParameters G) (paramsB : β → DiffieHellmanParameters G) : Prop :=
  Nonempty (FixedParametersEquivalence A B lenA lenB paramsA paramsB)

/-- The defining unfolding of `FixedParametersEquivalent`. -/
theorem fixedParametersEquivalent_iff {G : Type u} [CommGroup G] {α : Type v} {β : Type v}
    (A : α → Prop) (B : β → Prop) (lenA : α → ℕ) (lenB : β → ℕ)
    (paramsA : α → DiffieHellmanParameters G) (paramsB : β → DiffieHellmanParameters G) :
    FixedParametersEquivalent A B lenA lenB paramsA paramsB ↔
      Nonempty (FixedParametersEquivalence A B lenA lenB paramsA paramsB) :=
  sorry

/-- A parameter-preserving equivalence gives the chapter's `DeterministicPolyTimeEquivalent`. -/
theorem FixedParametersEquivalent.deterministicPolyTimeEquivalent {G : Type u} [CommGroup G]
    {α : Type v} {β : Type v} {A : α → Prop} {B : β → Prop} {lenA : α → ℕ} {lenB : β → ℕ}
    {paramsA : α → DiffieHellmanParameters G} {paramsB : β → DiffieHellmanParameters G}
    (h : FixedParametersEquivalent A B lenA lenB paramsA paramsB) :
    Ch11.DeterministicPolyTimeEquivalent A B lenA lenB :=
  sorry

end Ch11

end
