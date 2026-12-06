/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_2_6_UniformDivisibility
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Nat.Totient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports

/-!
# Exercise 8.2.6 — prime-divisibility events and Euler's totient product

An outcome `a` is chosen uniformly from `{0, …, n - 1}`, represented by `Fin n` with the uniform
law `ProbabilityTheory.uniformFin n`. For the distinct primes `p_1, …, p_r` of the factorization
`n = p_1^{e_1} ⋯ p_r^{e_r}`, the source's index set is the set `n.primeFactors` of distinct prime
divisors of `n`. The event `A_i` that `a` is divisible by `p i` is the concrete event
`ProbabilityTheory.uniformPrimeDivisibleEvent n p i`.

Clause (b) is stated for an arbitrary prime family `p : κ → ℕ` over `{0, …, n - 1}`: besides
distinctness, every prime `p j` is required to actually divide `n`. Without that hypothesis the
intersection `⋂ j ∈ J, A_j` can be empty while the claimed value `1 / ∏ j ∈ J, p_j` is not
(for example `n = 8`, `J = {j}` with `p j = 3`), so this hypothesis is mathematically necessary
and not merely a convenience. Clauses (a) and (c) index the events by a finite `κ` with `p`
injective and of range exactly `n.primeFactors`, so that `{A_i}` is precisely the source's
family of prime-divisor events.

Clause (a) is `P[⋂ i, A_iᶜ] = φ n / n` and clause (c) factors the same avoidance probability as
`∏ i, (1 - 1/p_i)`; clause (d) combines them into Euler's product formula, which is the
canonical mathlib statement `Nat.totient_eq_mul_prod_factors`.

The concrete event data and the counting/independence facts live in
`Ch8.Exercise_8_2_6_UniformDivisibility`; this file states the source's clauses `(a)`–`(c)` as
atomic labeled entries and records the canonical mathlib owner for the totient product formula
in part `(d)`.
-/

open MeasureTheory ProbabilityTheory Finset

universe u

@[expose] public section

/-- Exercise 8.2.6 (a): choosing `a` uniformly from `{0, …, n - 1}` with `n ≥ 2`, the probability
that `a` is divisible by none of the distinct prime divisors `p_i` of `n` is `φ n / n`, i.e.
`P[⋂ i, A_iᶜ] = φ n / n`, where `A_i = {a : Fin n | p i ∣ a.val}`.
The primes `p_1, …, p_r` are exactly the distinct prime divisors of `n`, so `p` is injective and
its range is the whole set `n.primeFactors`; `[Nonempty κ]` records that `n ≥ 2` has at least one
prime divisor. -/
theorem uniformPrimeDivisible_prob_totient_div (n : ℕ) (hn : 2 ≤ n) {κ : Type u} [Nonempty κ]
    (p : κ → ℕ) (hprime : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hrange : Set.range p = (n.primeFactors : Set ℕ)) :
    uniformFin n (⋂ i : κ, (uniformPrimeDivisibleEvent n p i)ᶜ) =
      ENNReal.ofReal ((Nat.totient n : ℚ) / (n : ℚ)) := sorry

/-- Exercise 8.2.6 (b): for `n ≥ 2` and any finite set `J` of indices indexing distinct
primes `p_j` that divide `n`, the probability that a uniformly chosen `a : Fin n` is divisible by
every `p_j` with `j ∈ J` is `(∏ j ∈ J, p_j)⁻¹`, i.e. `P[⋂ j ∈ J, A_j] = 1 / ∏ j ∈ J, p_j`.
For `J = ∅` the intersection is the whole sample space and the product is `1`. -/
theorem uniformPrimeDivisible_prob_biInter (n : ℕ) (hn : 2 ≤ n) {κ : Type u}
    (p : κ → ℕ) (hprime : ∀ i, Nat.Prime (p i)) (hdvd : ∀ i, p i ∣ n) (J : Finset κ)
    (hinj : Set.InjOn p (J : Set κ)) :
    uniformFin n (⋂ j ∈ J, uniformPrimeDivisibleEvent n p j) =
      ENNReal.ofReal ((∏ j ∈ J, (p j : ℚ))⁻¹) := sorry

/-- Exercise 8.2.6 (b): for `n ≥ 2`, the probability that a uniformly chosen
`a : Fin n` is divisible by a prime `p j` dividing `n` is `1 / p j`, i.e.
`P[A_j] = (p j)⁻¹`. The index `j` ranges over the source's index set `{1, …, r}`, so `p j` is
one of the distinct prime divisors of `n`. No upper-side bound such as `p j ≤ n - 1` is needed:
exactly `n / p j` outcomes of `{0, …, n - 1}` are divisible by `p j` whenever `0 < p j ≤ n`. -/
theorem uniformPrimeDivisible_prob_singleton (n : ℕ) (hn : 2 ≤ n) {κ : Type u} (p : κ → ℕ)
    (hprime : ∀ i, Nat.Prime (p i)) (hdvd : ∀ i, p i ∣ n) (i : κ) :
    uniformFin n (uniformPrimeDivisibleEvent n p i) = ENNReal.ofReal ((p i : ℚ)⁻¹) := sorry

/-- Exercise 8.2.6 (c): for `n ≥ 2` and the distinct prime divisors `p_i` of `n`, the
probability that a uniformly chosen `a : Fin n` is divisible by no `p_i` factors as
`P[⋂ i, A_iᶜ] = ∏ i, (1 - 1/p_i)`. The product is taken in `ℚ` (so the empty family would give
`1`) and then converted to `ENNReal`; `[Nonempty κ]` records that `n ≥ 2` has prime divisors. -/
theorem uniformPrimeDivisible_complements_prob (n : ℕ) {κ : Type u} [Fintype κ] [Nonempty κ]
    (hn : 2 ≤ n) (p : κ → ℕ) (hprime : ∀ i, Nat.Prime (p i))
    (hinj : Function.Injective p) (hrange : Set.range p = (n.primeFactors : Set ℕ)) :
    uniformFin n (⋂ i : κ, (uniformPrimeDivisibleEvent n p i)ᶜ) =
      ENNReal.ofReal (∏ i : κ, (1 - ((p i : ℚ))⁻¹)) := sorry

end

section ReuseChecks

/- Exercise 8.2.6 (b): the mutual independence of the events
`A_i = {a : Fin n | p i ∣ a.val}` indexed by distinct primes dividing `n`, under the uniform law
`uniformFin n`. The canonical project owner is reused directly; measurability of the events is
derived for the discrete measurable structure on `Fin n`. -/
#check @iIndepSet_uniformPrimeDivisible

/- Exercise 8.2.6 (d): combining parts (a) and (c), Euler's totient product formula over the
distinct prime factors of `n` is the canonical mathlib statement
`(φ n : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)`, reused verbatim. -/
#check @Nat.totient_eq_mul_prod_factors

end ReuseChecks

open scoped ENNReal BigOperators
open ProbabilityTheory
/-- All four parts of the exercise also include the positive modulus n=1 and its empty prime set. -/

public theorem AntStatements.Ch8.uniform_divisibility_totient (n : ℕ) [NeZero n] :
    let μ := (PMF.uniformOfFintype (Fin n)).toMeasure
    μ {a | a.val.Coprime n} = ENNReal.ofReal ((n.totient : ℝ) / n) ∧
    (∀ J : Finset ℕ, J ⊆ n.primeFactors →
      μ {a | ∀ p ∈ J, p ∣ a.val} = (∏ p ∈ J, (p : ℝ≥0∞))⁻¹) ∧
    iIndepSet (fun p : (n.primeFactors : Set ℕ) => {a : Fin n | p.val ∣ a.val}) μ ∧
    μ (⋂ p ∈ n.primeFactors, {a : Fin n | ¬ p ∣ a.val}) =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ≥0∞)⁻¹) ∧
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by sorry
