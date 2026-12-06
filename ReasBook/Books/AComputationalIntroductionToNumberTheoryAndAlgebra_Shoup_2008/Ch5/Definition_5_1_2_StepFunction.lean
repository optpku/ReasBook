/-
Authors: Yankun Wang
-/

module

public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Step functions: functions changing value only at a discrete set of points

Shoup, Definition 5.1.2: a *step function* is a function that "changes values only at a discrete
set of points". This module owns the reusable predicate `Function.IsStepFunction` capturing that
notion for real-indexed functions, together with the companion API (`_iff` normal form, the
constant example, and composition along a continuous injective reindexing of the domain).

The observable content of the predicate is proof-only "whether" content, so we state it in `Prop`
over the ambient function type `ℝ → α` (unbundled, in the style of `Monotone`, `Continuous`, and
the bundled `LocallyConstant` structure), rather than packaging a carrier. A step function is not
the same as a locally constant function: local constancy at *every* point is strictly stronger,
while a step function is allowed a discrete set of jumps. Nor does the source require the discrete
set of change points to be finite: for `π(x)` the change points are the primes, a discrete but
infinite subset of `ℝ`.
-/

open Topology

@[expose] public section

namespace Function

/-- The set of points at which `f : ℝ → α` changes value: `x` is a change point of `f` when `f` is
not locally constant at `x`, i.e. `f` takes values different from `f x` arbitrarily close to `x`.
This is the intrinsic reading of "the points at which `f` changes value". -/
def changeSet {α : Type u} (f : ℝ → α) : Set ℝ := {x | ¬ ∀ᶠ y in 𝓝 x, f y = f x}

/-- Membership in the change set of `f`: `x` is a change point of `f` exactly when `f` is not
locally constant at `x`. -/
theorem mem_changeSet {α : Type u} (f : ℝ → α) (x : ℝ) :
    x ∈ changeSet f ↔ ¬ ∀ᶠ y in 𝓝 x, f y = f x :=
  sorry

/-- The defining unfolding of `Function.changeSet`. -/
theorem changeSet_def {α : Type u} (f : ℝ → α) :
    changeSet f = {x | ¬ ∀ᶠ y in 𝓝 x, f y = f x} :=
  sorry

/-- A step function: `f : ℝ → α` changes value only at a discrete set of points. Concretely,
all of its change points lie in a discrete subset of `ℝ`. The change points are the `x` at which
`f` is not locally constant, so that a step function is locally constant away from a discrete set
of "steps". -/
def IsStepFunction {α : Type u} (f : ℝ → α) : Prop :=
  ∃ s : Set ℝ, IsDiscrete s ∧ changeSet f ⊆ s

/-- The normal form of `Function.IsStepFunction`: `f` is a step function exactly when its change
points form a discrete subset of `ℝ`. This is the spec lemma unfolding the definition to the
source's "changes values only at a discrete set of points". -/
theorem isStepFunction_iff {α : Type u} (f : ℝ → α) :
    IsStepFunction f ↔ IsDiscrete (changeSet f) :=
  sorry

/-- The constant function is a step function: it never changes value, so its change set is empty. -/
theorem isStepFunction_const {α : Type u} (c : α) :
    IsStepFunction (fun _ : ℝ => c) :=
  sorry

/-- Transport of the step-function property along a continuous injective reindexing of the
domain: if `f` is a step function and `g : ℝ → ℝ` is continuous and injective, then `f ∘ g` is a
step function. Continuity is needed because `Function.Injective g` alone does not transport
`changeSet f` into `changeSet (f ∘ g)`: the inverse image `g ⁻¹' changeSet f` must again be discrete,
which is exactly what continuity supplies here. -/
theorem IsStepFunction.comp_continuous {α : Type u} {f : ℝ → α} (hf : IsStepFunction f)
    {g : ℝ → ℝ} (hg : Continuous g) (hgi : Function.Injective g) :
    IsStepFunction (f ∘ g) :=
  sorry

end Function
