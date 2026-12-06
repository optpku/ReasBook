/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_3_6_Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Exercise 8.3.6 — residues of a uniform variable

Let `n` be a positive integer and let `X` be a random variable uniformly distributed over
`{0, …, n - 1}`, i.e. `HasLaw X (uniformFin n) μ`. For each positive divisor `d` of `n` the
source defines the random variable `X_d := X mod d`, owned here by the concrete map
`reduceMod n d : Fin n → Fin d`. The two claims of the source are stated below as atomic labeled
entries:

* `Exercise 8.3.6 (a)`: if `d` divides `n`, then `X_d` is uniformly distributed over
  `{0, …, d - 1}`;
* `Exercise 8.3.6 (b)`: for divisors `d_1, …, d_k` of `n`, the family `{X_{d_i}}` is mutually
  independent if and only if `{d_i}` is pairwise relatively prime.

Mutual independence is mathlib's `ProbabilityTheory.iIndepFun` and pairwise coprimality is
`Pairwise` with `Nat.Coprime`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Exercise 8.3.6 (a): if `d` is a positive divisor of the positive integer `n`, then the
reduction `X_d := X mod d` of a variable `X` uniformly distributed over `{0, …, n - 1}` is
uniformly distributed over `{0, …, d - 1}`. -/
theorem reduceMod_hasLaw (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdvd : d ∣ n) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin n} (hX : HasLaw X (uniformFin n) μ) :
    HasLaw (fun ω ↦ reduceMod n d hd (X ω)) (uniformFin d) μ := sorry

/-- Exercise 8.3.6 (a), sample-space-free form: the law of the reduction `X mod d` under the
uniform law on `{0, …, n - 1}` is the uniform law on `{0, …, d - 1}`, whenever `d` is a positive
divisor of `n`. -/
theorem map_reduceMod_uniformFin (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdvd : d ∣ n) :
    Measure.map (reduceMod n d hd) (uniformFin n) = uniformFin d := sorry

/-- Exercise 8.3.6 (a), point-mass form: for a positive divisor `d` of `n` and any residue
`i ∈ {0, …, d - 1}`, the reduction `X mod d` of a uniform variable `X` on `{0, …, n - 1}` hits
`i` with probability `1 / d`. -/
theorem reduceMod_hasLaw_singleton (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdvd : d ∣ n)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Fin n} (hX : HasLaw X (uniformFin n) μ)
    (i : Fin d) :
    μ {ω | reduceMod n d hd (X ω) = i} = 1 / d := sorry

/-- Exercise 8.3.6 (b): for divisors `d_i` of a positive integer `n`, the family
`{X_{d_i}}_{i ∈ ι}` of reductions `X mod d_i` of a uniform variable `X` on `{0, …, n - 1}` is
mutually independent if and only if the moduli `{d_i}_{i ∈ ι}` are pairwise relatively prime. -/
theorem iIndepFun_reduceMod_iff_pairwise_coprime {ι : Type v} [Finite ι] (n : ℕ) (hn : 0 < n)
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (hdvd : ∀ i, d i ∣ n) :
    iIndepFun (fun i ↦ reduceMod n (d i) (hd i)) (uniformFin n) ↔
      Pairwise fun i j ↦ Nat.Coprime (d i) (d j) := sorry

/-- Exercise 8.3.6 (b), sample-space form: with `X` a variable uniformly distributed over
`{0, …, n - 1}`, the family `{X mod d_i}` is mutually independent under `μ` if and only if the
moduli `{d_i}` are pairwise relatively prime. -/
theorem iIndepFun_reduceMod_comp_iff_pairwise_coprime {ι : Type v} [Finite ι] (n : ℕ) (hn : 0 < n)
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (hdvd : ∀ i, d i ∣ n) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin n} (hX : HasLaw X (uniformFin n) μ) :
    iIndepFun (fun i ↦ fun ω ↦ reduceMod n (d i) (hd i) (X ω)) μ ↔
      Pairwise fun i j ↦ Nat.Coprime (d i) (d j) := sorry

end ProbabilityTheory

/-! Canonical mathlib owners reused by this item:
* `uniformOn` and its finite-event value lemma own the uniform law on a finite set;
* `HasLaw` owns `X ~ uniformFin n` via `μ.map X = uniformFin n`;
* `iIndepFun` owns mutual independence of a finite family of random variables;
* `Nat.Coprime` and `ZMod.prodEquivPi` (the Chinese remainder theorem) are the arithmetic
  engine underlying claim (b). -/
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.uniformOn_apply_finset
#check @ProbabilityTheory.HasLaw
#check @ProbabilityTheory.iIndepFun
#check @ProbabilityTheory.iIndepFun_iff
#check @Nat.Coprime
#check @ZMod.prodEquivPi
#check @MeasureTheory.Measure.map_map
