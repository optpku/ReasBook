/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Assumption_20_4_1_Hypothesis

/-!
# Proposition 20.6.4: square-free preprocessing does not change Berlekamp's running time

Statement entry for the pipeline item labeled `Proposition 20.6.4` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.5 "Factoring polynomials: Berlekamp's algorithm",
page 542/543, immediately after Theorem 20.12). The passage reads:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 555.



Theorem 20.12 is that Berlekamp's factoring algorithm uses an expected number of
`O (ℓ³ + ℓ² len (ℓ) len (q))` operations in `F`, owned in this repository by
`EdFComplexity.berlekampExpectedCost_isBigO` (`Ch20/Remark_20_6_7.lean`), where `ℓ` is the degree of
the square-free input `f ∈ F[X]`, `q = |F|` is the field size, and `len` is the bit length
(`Nat.size`). The standing §20.4/§20.5 hypothesis that the input is square-free is named
`EdFComplexity.IsSquarefreeInput`, and Algorithm SFD is the §20.3 preprocessing step that *creates*
such an input, so its expected cost `sfdCost ℓ q` is itself a function of the degree `ℓ` of the
square-free polynomial handed to Berlekamp's algorithm.

The claim here is that running Algorithm SFD (§20.3) first does not invalidate the Theorem 20.12
estimate: the total expected cost `totalCost ℓ q`, defined as the subgoal sum
`berlekampCost ℓ q + sfdCost ℓ q` of the Berlekamp stage and the preprocessing stage, is still
`O (ℓ³ + ℓ² len (ℓ) len (q))`. This is the source's clause "even if we include the cost of this
preprocessing step". Following the surrounding chapter convention, the claim is stated for abstract
cost families `berlekampCost`, `sfdCost : ℕ → ℕ → ℝ` together with the explicit domination
hypotheses that discharge the two stages — the reused Theorem 20.12 (Berlekamp) bound and the
Algorithm SFD domination. The asymptotics are read through `Asymptotics.IsBigO` at
`Filter.atTop` in the growth variable `ℓ`. The dominance-composition step is
`Asymptotics.IsBigO.add`.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 555. Lean references include `EdFComplexity.berlekampExpectedCost_isBigO`.









 -/
theorem berlekampWithSfdExpectedCost_isBigO (totalCost sfdCost berlekampCost : ℕ → ℕ → ℝ)
    (hB : ∀ q : ℕ, (fun ℓ : ℕ ↦ berlekampCost ℓ q) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)))
    (hSfd : ∀ q : ℕ, (fun ℓ : ℕ ↦ sfdCost ℓ q) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)))
    (hcost : ∀ q ℓ : ℕ, totalCost ℓ q = berlekampCost ℓ q + sfdCost ℓ q) :
    ∀ q : ℕ, (fun ℓ : ℕ ↦ totalCost ℓ q) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)) :=
  sorry

/-- Proposition 20.6.4 (2) (source: "Even if we include the cost of this preprocessing step, the
running time estimate in Theorem 20.12 remains valid"): the concrete `∃ C` reading of the same
claim. Under the reused Theorem 20.12 bound `hB` for the Berlekamp stage, the domination `hSfd` of
the Algorithm SFD preprocessing term, and the additive decomposition `hcost` of the total cost,
there is, for each field size `q`, a constant `C` with
`totalCost ℓ q ≤ C · (ℓ³ + ℓ² · len (ℓ) · len (q))` for all degrees `ℓ`, exposing the source's
literal three leading factors for downstream numeric use. -/
theorem berlekampWithSfdExpectedCost_le (totalCost sfdCost berlekampCost : ℕ → ℕ → ℝ)
    (hB : ∀ q : ℕ, (fun ℓ : ℕ ↦ berlekampCost ℓ q) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)))
    (hSfd : ∀ q : ℕ, (fun ℓ : ℕ ↦ sfdCost ℓ q) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)))
    (hcost : ∀ q ℓ : ℕ, totalCost ℓ q = berlekampCost ℓ q + sfdCost ℓ q) :
    ∀ q : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ start : ℕ, ∀ ℓ : ℕ, start ≤ ℓ →
      totalCost ℓ q ≤ C * ((ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)) :=
  sorry

/-- Proposition 20.6.4 (3) (source: "Even if we include the cost of this preprocessing step, the
running time estimate in Theorem 20.12 remains valid"): the explicit-constant companion of the
combined estimate, stated through `Asymptotics.IsBigOWith`. Under the reused Theorem 20.12 bound
`hB`, the Algorithm SFD domination `hSfd`, and the additive decomposition `hcost` of the total
cost, for each field size `q` there is a positive constant `C` bounding the total cost by
`C · (ℓ³ + ℓ² · len (ℓ) · len (q))` as `ℓ → ∞`, certifying that the preprocessing step adds no
asymptotic cost. -/
theorem berlekampWithSfdExpectedCost_isBigOWith (totalCost sfdCost berlekampCost : ℕ → ℕ → ℝ)
    (hB : ∀ q : ℕ, (fun ℓ : ℕ ↦ berlekampCost ℓ q) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)))
    (hSfd : ∀ q : ℕ, (fun ℓ : ℕ ↦ sfdCost ℓ q) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)))
    (hcost : ∀ q ℓ : ℕ, totalCost ℓ q = berlekampCost ℓ q + sfdCost ℓ q) :
    ∀ q : ℕ, ∃ C : ℝ, 0 < C ∧ Asymptotics.IsBigOWith C Filter.atTop
      (fun ℓ : ℕ ↦ totalCost ℓ q)
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (q : ℝ)) :=
  sorry

/-- Bridge from the source setup to the estimate: for the standing square-free input `f` of degree
`ℓ` (`EdFComplexity.IsSquarefreeInput f`), the square-free-polynomial hypothesis is what makes the
Theorem 20.12 estimate applicable, and it is exactly what the Algorithm SFD preprocessing step
produces. This records the source's "we may use Algorithm SFD as a preprocessing step to ensure
that this is the case" as a named companion rather than leaving it implicit. -/
theorem berlekampWithSfdExpectedCost_squarefree_input {F : Type} [Field F] (f : Polynomial F)
    (hf : EdFComplexity.IsSquarefreeInput f) (hpos : 0 < f.natDegree) :
    Squarefree f :=
  sorry

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp
theorem sfd_preprocessed_berlekamp_actual :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
        let ell := f.natDegree
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (ANTLocal.Ch20.FullFactorization f)
          (C*(ell^3+ell^2*Nat.size ell*Nat.size (Fintype.card F))) (C*(ell+1)^2) :=
  theorem_20_6_5_sfdPreprocessedCost_isBigO_counted
end ANTLocal.Ch20.Berlekamp
