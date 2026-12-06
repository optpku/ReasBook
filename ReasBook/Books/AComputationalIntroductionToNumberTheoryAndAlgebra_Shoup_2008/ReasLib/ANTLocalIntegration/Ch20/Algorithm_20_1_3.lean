/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_3_RIP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_2

/-!
# Algorithm 20.1.3: RIP, random generation of a monic irreducible polynomial

Statement entry for the pipeline item labeled `Algorithm 20.1.3` (printed as Algorithm RIP of
Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.1 "Tests for and
constructing irreducible polynomials"). On input a positive integer `ℓ`, RIP generates a monic
irreducible polynomial `f ∈ F[X]` of degree `ℓ` by the loop

`repeat { choose c₀, …, c_{ℓ-1} ∈ F at random; set f ← X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ; test if f is
irreducible using Algorithm IPT }; until f is irreducible; output f`

The loop's concrete data and its correctness statements are owned by the directly importable
foundation module `Ch20.Algorithm_20_1_3_RIP`: the structure `RIP.RandomIrreducible` carries the
input degree, the execution probability measure, the sampled coefficient family, and the stopping
event; `RIP.polynomial` is the source's explicit `X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ`; and the output
`RIP.RandomIrreducible.output` is defined as that assembled polynomial. The stopping test is the
verified executable Algorithm IPT verdict `Ipt.IsIpt` of the separate item Algorithm IPT, converted
to `Irreducible` through `Ipt.isIpt_iff_irreducible`.

This item formalizes one RIP trial: a single sampled coefficient family together with the
almost-sure event, under the sampling law conditioned on stopping, that it passes Algorithm IPT.
The `repeat`/`until` loop, with its
`ℕ`-indexed coefficient family, first-success stopping time and termination law, will be
introduced as a companion declaration rather than being claimed by the structure here; the
expected-cost and output-uniformity content
(Theorem 20.2) is a separate source item and is not part of this statement.
-/

open MeasureTheory Polynomial

public section

namespace RIP

namespace RandomIrreducible

variable {F : Type u} [Field F] [Fintype F] {Ω : Type u} [MeasurableSpace Ω]

/-- Algorithm 20.1.3 (Algorithm RIP): under the sampling law conditioned on the stopping event
"until `f` is irreducible using Algorithm IPT", the output `f = X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ` is
irreducible on almost every execution. The output is assembled from the sampled coefficients by
`RIP.polynomial`, is monic of degree the positive input degree `ℓ` (`output_monic`,
`output_natDegree`), and passes Algorithm IPT by `stop`; monicity, degree `ℓ` and `ℓ_pos` are the
side conditions of `Ipt.isIpt_iff_irreducible`. -/
theorem algorithm_20_1_3_output_irreducible (A : RandomIrreducible F Ω) :
    ∀ᵐ ω ∂A.P, Irreducible (output A ω) := sorry

end RandomIrreducible

end RIP

/- Canonical anchors behind the statement: the source's monic degree-`ℓ` family
`X^ℓ + ∑_{i<ℓ} cᵢ Xⁱ` is a `Polynomial.Monic` polynomial of degree `Polynomial.natDegree`; the
source's irreducibility is mathlib's `Irreducible`, connected to Algorithm IPT by
`Ipt.isIpt_iff_irreducible`; and the assembled family lives in `Polynomial.X`. -/
#check @Polynomial.Monic
#check @Polynomial.natDegree
#check @Polynomial.X
#check @Irreducible
#check @Ipt.isIpt_iff_irreducible

end


@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation ANTLocal.Ch20

namespace RIP

/-- The proposed polynomial before any conditioning on the IPT verdict. -/
noncomputable def candidate {F : Type*} [Field F] {ell : ℕ} (c : Fin ell → F) : F[X] :=
  X^ell + ∑ i, monomial i.val (c i)

noncomputable def firstAccepted {F : Type*} [Field F] [Fintype F] {ell : ℕ}
    (draws : List (Fin ell → F)) : Option F[X] :=
  (draws.find? fun c ↦ Ipt.IsIpt (candidate c)).map candidate

noncomputable def acceptanceProbability (F : Type*) [Field F] [Fintype F] (ell : ℕ) : ℚ :=
  ((Finset.univ.filter fun c : Fin ell → F ↦ Ipt.IsIpt (candidate c) = true).card : ℚ) /
    (Fintype.card F : ℚ)^ell

theorem repeated_trials_and_output {F : Type*} [Field F] [Fintype F] (ell : ℕ) (he : 0 < ell) :
    1 / (2*(ell : ℚ)) ≤ acceptanceProbability F ell ∧
    (∀ n : ℕ,
      ((Finset.univ.filter fun draws : Fin n → Fin ell → F ↦
        firstAccepted (List.ofFn draws) = none).card : ℚ) /
        (Fintype.card F : ℚ)^(n*ell) = (1-acceptanceProbability F ell)^n) ∧
    ∀ (draws : List (Fin ell → F)) (f : F[X]), firstAccepted draws = some f →
      f.Monic ∧ f.natDegree = ell ∧ Irreducible f := by sorry

/-- Independent uniform field draws and the finite IPT subroutine produce
an actual random program with uniform irreducible output. -/
theorem rip_field_program :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        uniformIrreducibleGenerator (F := F) code (fun ell ↦ C*ell^4*Nat.size (Fintype.card F)) :=
  random_irreducible_polynomial_algorithm

theorem rip_field_program_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        countedUniformIrreducibleGenerator (F := F) code
          (fun ell ↦ C*ell^4*Nat.size (Fintype.card F)) :=
  random_irreducible_polynomial_algorithm_counted
end RIP
