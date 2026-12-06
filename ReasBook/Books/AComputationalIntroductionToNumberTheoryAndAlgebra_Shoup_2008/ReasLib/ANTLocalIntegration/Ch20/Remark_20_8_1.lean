/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Remark 20.8.1: Shoup's asymptotically fastest probabilistic construction

Statement entry for the pipeline item labeled `Remark 20.8.1` (Shoup, *A Computational Introduction
to Number Theory and Algebra*, §20.7 "Notes"). The source reads:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 564.




The remark is bibliographic: it names Shoup's algorithm, its expected operation-count scale, and the
contrast with the generate-and-test paradigm of Algorithm RIP, but it specifies no algorithm, sample
space, output law, or comparative class of probabilistic constructions. Neither mathlib nor this
repository owns a formalization of Shoup's construction, and the "asymptotically fastest" and
"completely different approach" clauses have no formal paradigm owner. Hence this item carries no
formalized assertion and introduces no declaration or data.

The only formal vocabulary of the remark that has a canonical owner is the asymptotic cost notation,
`Asymptotics.IsBigO` (with `Asymptotics.IsLittleO` supplying the `o (1)` exponent corrections), which
this file records as canonical reuse alongside the verbatim source label.
-/

public section

#check Asymptotics.IsBigO
#check Asymptotics.IsLittleO

/- Remark 20.8.1:

Shoup's [96] probabilistic algorithm for constructing an irreducible polynomial
of given degree `ℓ` over a finite field `F` of order `q` uses an expected number of
`O (ℓ^(2 + o (1)) + ℓ^(1 + o (1)) len (q))` operations in `F`, and does not follow the
generate-and-test paradigm of Algorithm RIP. The cost class is expressed with
`Asymptotics.IsBigO` and the vanishing exponents with `Asymptotics.IsLittleO`; the speed
classification and the non-generate-and-test contrast are bibliographic and are not asserted by a
Lean declaration. -/
#check (Asymptotics.IsBigO)

end

@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20
theorem shoup_irreducible_construction :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ ell : ℕ,
        0 < ell → N ≤ ell →
        CountedRandomFieldRAM.Within code ⟨[ell,Fintype.card F],[]⟩
          (fun out ↦ ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = ell ∧
            polynomialOutput out f)
          (ENNReal.ofReal (C * (Real.rpow ell (2+ε) +
            Real.rpow ell (1+ε)*Nat.size (Fintype.card F)))) := by sorry
end ANTLocal.Ch20
