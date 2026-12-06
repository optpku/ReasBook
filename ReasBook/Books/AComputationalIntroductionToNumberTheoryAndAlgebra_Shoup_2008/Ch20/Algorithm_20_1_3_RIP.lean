/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_1_Ipt
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Algorithm RIP: generating a random monic irreducible polynomial of prescribed degree

This module owns the reusable data of Algorithm RIP of §20.1 of Shoup, *A Computational
Introduction to Number Theory and Algebra*. On input a positive integer `ℓ`, RIP generates a
monic irreducible polynomial `f ∈ F[X]` of degree `ℓ` by the loop

`repeat { choose c₀, …, c_{ℓ-1} ∈ F at random; set f ← X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ; test if f is
irreducible using Algorithm IPT }; until f is irreducible; output f`

The ambient field `F` is finite (source §20 preamble), the sample space `Ω` with its probability
measure `P` models one execution of RIP, and the sampled coefficient family
`coeff : Ω → Fin ℓ → F` with the assembled polynomial `RIP.polynomial ℓ coeff ω` are explicit data.
The output is not independent data: `RIP.RandomIrreducible.output` is defined as the assembled
polynomial of the sampled coefficients. Irreducibility is provided by Algorithm IPT, whose
executable verdict is `Ipt.IsIpt`; the stopping condition is expressed through that verdict and is
converted to `Irreducible` by the verified bridge `Ipt.isIpt_iff_irreducible`.

This item formalizes one unconditioned RIP trial: a single sampled coefficient family together
with the almost-sure event that it passes Algorithm IPT. The `repeat`/`until` loop, with its
`ℕ`-indexed coefficient family, first-success stopping time and termination law, is a companion
declaration rather than part of this structure.
-/

open MeasureTheory Polynomial
open scoped BigOperators

public section

universe u

namespace RIP

variable {F : Type u} [Field F]
variable {Ω : Type u} [MeasurableSpace Ω]

/-- The source's `set f ← X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ`: the monic degree-`n` polynomial assembled from
the sampled coefficient family `c ω : Fin n → F`. -/
noncomputable def polynomial (n : ℕ) (c : Ω → Fin n → F) (ω : Ω) : F[X] :=
  (X : F[X]) ^ n + ∑ i : Fin n, C (c ω i) * X ^ (i : ℕ)

/-- The assembled polynomial `X^n + ∑_{i<n} cᵢ Xⁱ` is monic of degree `n`. -/
theorem polynomial_monic (n : ℕ) (c : Ω → Fin n → F) (ω : Ω) :
    (polynomial n c ω).Monic ∧ (polynomial n c ω).natDegree = n := sorry

/-- The data of one unconditioned Algorithm RIP trial: the positive input degree `ℓ`, the execution
probability measure `P`, the sampled coefficient family `coeff`, and the almost-sure stopping
event `stop`. The source's `choose c₀, …, c_{ℓ-1} ∈ F at random; set
f ← X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ` is the sampled family `coeff` assembled by `polynomial`; the stopping
condition `until f is irreducible using Algorithm IPT` is `stop`. The `repeat`/`until` loop and
its termination law are not carried by this structure and are introduced by a companion
declaration. -/
structure RandomIrreducible (F : Type u) [Field F] [Fintype F] (Ω : Type u)
    [MeasurableSpace Ω] where
  /-- The input degree `ℓ`, a positive integer in the source. -/
  ℓ : ℕ
  /-- The source's hypothesis that the input degree `ℓ` is positive. -/
  ℓ_pos : 0 < ℓ
  /-- The execution probability measure `P` on the sample space `Ω`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The sampled coefficient family `c₀, …, c_{ℓ-1} ∈ F` chosen at random in this trial. -/
  coeff : Ω → Fin ℓ → F
  /-- The source's stopping condition `until f is irreducible using Algorithm IPT`: on almost
  every execution the sampled polynomial passes Algorithm IPT. -/
  stop : ∀ᵐ ω ∂P, Ipt.IsIpt (polynomial ℓ coeff ω) = true

variable [Fintype F]

namespace RandomIrreducible

/-- The output `f` of this trial: the monic polynomial `X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ` assembled from the
sampled coefficients, as defined rather than as independent data. -/
noncomputable def output (A : RandomIrreducible F Ω) (ω : Ω) : F[X] :=
  polynomial A.ℓ A.coeff ω

/-- Every trial output is monic: `output A ω` is the assembled polynomial
`X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ`, whose leading term is `X^ℓ`. -/
theorem output_monic (A : RandomIrreducible F Ω) :
    ∀ᵐ ω ∂A.P, (output A ω).Monic := sorry

/-- Every trial output has degree `ℓ`, the input degree recorded in the structure. -/
theorem output_natDegree (A : RandomIrreducible F Ω) :
    ∀ᵐ ω ∂A.P, (output A ω).natDegree = A.ℓ := sorry

/-- The structure's `stop` field, stated for `output`: on almost every execution under `P`, in
accordance with the sampling law conditioned on stopping, the output passes Algorithm IPT. -/
theorem output_mem_irreducibles (A : RandomIrreducible F Ω) :
    ∀ᵐ ω ∂A.P, Ipt.IsIpt (output A ω) = true := sorry

/-- Under the sampling law conditioned on the stopping event `stop`, the output is irreducible:
the output is monic of positive degree `ℓ`, where positivity is the source hypothesis `ℓ_pos`,
and Algorithm IPT accepts it almost surely by `stop`. -/
theorem output_irreducible (A : RandomIrreducible F Ω) :
    ∀ᵐ ω ∂A.P, Irreducible (output A ω) := sorry

/-- Companion construction `def` for `RandomIrreducible`, filling every field with real data: the
input degree `ℓ` and its positivity, the execution measure `P`, the sampled coefficient family,
and the stopping event. The output is derived from the sampled coefficients. -/
def ofSampler (ℓ : ℕ) (ℓ_pos : 0 < ℓ) (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (coeff : Ω → Fin ℓ → F)
    (stop : ∀ᵐ ω ∂P, Ipt.IsIpt (polynomial ℓ coeff ω) = true) :
    RandomIrreducible F Ω where
  ℓ := ℓ
  ℓ_pos := ℓ_pos
  P := P
  isProbabilityMeasure := hP
  coeff := coeff
  stop := stop

end RandomIrreducible

end RIP

end
