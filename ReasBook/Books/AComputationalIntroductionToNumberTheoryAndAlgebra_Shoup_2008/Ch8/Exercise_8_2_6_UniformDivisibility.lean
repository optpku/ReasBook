/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_3_6_Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Nat.Totient

/-!
# Uniform divisibility events for the prime factors of `n`

The experiment of Exercise 8.2.6 chooses an outcome `a` uniformly from `{0, …, n - 1}`, which
is the canonical type `Fin n` with the uniform law `ProbabilityTheory.uniformFin n`. For a prime
`p`, the event that `a` is divisible by `p` is the literal subset `{a : Fin n | p ∣ a.val}`.

This module owns the concrete event data `uniformPrimeDivisible`, the index family
`uniformPrimeDivisibleEvent`, and the counting and independence facts for that family. The
events are explicit `Set (Fin n)` data; only the counting and independence propositions are
deferred. Outcomes are counted in `{0, …, n - 1}`, so a prime larger than `n` divides only the
outcome `0`; the source-facing statements therefore index the events by `n.primeFactors`.
-/

open MeasureTheory ProbabilityTheory Finset

@[expose] public section

namespace ProbabilityTheory

universe u

/-- The event that an outcome `a : Fin n` is divisible by `p a`. This is the source's event
`A_i`, the subset of `{0, …, n - 1}` cut out by divisibility by the `a`-indexed prime. -/
def uniformPrimeDivisible (n : ℕ) {κ : Type u} (p : κ → ℕ) (a : κ) : Set (Fin n) :=
  {x | p a ∣ x.val}

/-- Value reading of the divisibility event: `uniformPrimeDivisible n p a` consists exactly of
the outcomes `x : Fin n` whose underlying value is divisible by `p a`. -/
theorem uniformPrimeDivisible_apply (n : ℕ) {κ : Type u} (p : κ → ℕ) (a : κ) :
    uniformPrimeDivisible n p a = {x : Fin n | p a ∣ x.val} := rfl

/-- The event family `A_i` indexed by a finite type `κ`, consumed by the independence API. -/
def uniformPrimeDivisibleEvent (n : ℕ) {κ : Type u} (p : κ → ℕ) : κ → Set (Fin n) :=
  fun i ↦ uniformPrimeDivisible n p i

/-- Value reading of the indexed event family: the `i`-th event is `{x : Fin n | p i ∣ x.val}`. -/
theorem uniformPrimeDivisibleEvent_apply (n : ℕ) {κ : Type u} (p : κ → ℕ) (i : κ) :
    uniformPrimeDivisibleEvent n p i = {x : Fin n | p i ∣ x.val} := rfl

/-- The number of outcomes in `{0, …, n - 1}` divisible by every prime `p j` with `j ∈ J` is
`n / ∏ j ∈ J, p j`, provided the primes in `J` are distinct. This is the counting form of the
source's intersection probability in part (b), with no multiplicative collision among the
primes indexed by `J`. -/
theorem uniformPrimeDivisible_finset_card (n : ℕ) {κ : Type u} [Fintype κ] [DecidableEq κ]
    (p : κ → ℕ) (hprime : ∀ i, Nat.Prime (p i)) (J : Finset κ)
    (hinj : Set.InjOn p (J : Set κ)) :
    #{x : Fin n | ∀ j ∈ J, p j ∣ x.val} = n / ∏ j ∈ J, p j := sorry

/-- Complement reading of the indexed event family: `x` avoids the `i`-th event exactly when
`p i` does not divide `x.val`. -/
theorem uniformPrimeDivisibleEvent_compl_apply (n : ℕ) {κ : Type u} (p : κ → ℕ) (i : κ) :
    (uniformPrimeDivisibleEvent n p i)ᶜ = {x : Fin n | ¬ p i ∣ x.val} := rfl

/-- The prime-divisibility events `{A_i}` of a uniform outcome on `{0, …, n - 1}` are mutually
independent, whenever the primes `p i` are distinct and each divides `n`. This is the
mutual-independence conclusion of part (b). The events are measurable for the canonical
discrete measurable structure on `Fin n`, so no measurability hypothesis is needed; the finite
conditioning product is supplied by the canonical `iIndepSet.meas_biInter`. -/
theorem iIndepSet_uniformPrimeDivisible (n : ℕ) {κ : Type u} (p : κ → ℕ)
    (hprime : ∀ i, Nat.Prime (p i)) (hdvd : ∀ i, p i ∣ n) (hinj : Function.Injective p) :
    iIndepSet (uniformPrimeDivisibleEvent n p) (uniformFin n) := sorry

end ProbabilityTheory
