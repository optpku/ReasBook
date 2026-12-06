/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_2_2_Cost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_2_2_Space
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_2_5

/-!
# Proposition 20.2.2: worst-case cost and space of minimal polynomials by `q`-th powering

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.2,
`Proposition 20.2.2`): with `F` a field of order `q = #F`, `ℓ` bounding the extension degree
`[E : F]`, and `k ≤ ℓ` the length of the successive `q`-th powering scan of an element
`α ∈ E` (Exercise 20.2.2, `Ch20.Exercise_20_2_2_Frobenius`):

- in the worst case (`k = ℓ`) the algorithm uses `O(ℓ³ · len q)` operations in `F`;
- a reasonably careful implementation stores a constant number of elements of `E`, hence
  needs space for `O(ℓ)` elements of `F`.

Both statements are formalized in the asymptotic variable `ℓ` with `q = #F` fixed. The
concrete complete budget `MinpolyFrobenius.minpolyCost` is defined in
`Ch20.Proposition_20_2_2_Cost` and the space model `MinpolyFrobenius.elemSpace` in
`Ch20.Proposition_20_2_2_Space`; the label-associated theorems below are their source-facing
specializations. The informal comparison with the §18.5 algorithm ("comparable for very small
`q`", "much less efficient for large `q`") carries no quantitative claim and is not
formalized.

`len q = Nat.size q` is the binary length throughout this chapter.
-/

universe u

public section

open Filter Asymptotics

namespace MinpolyFrobenius

/-- Proposition 20.2.2 (1): with `q = #F`, the worst-case cost `minpolyCost ℓ (#F) ℓ` of the
complete §20.2 algorithm (maximal scan length `k = ℓ`) is `O(ℓ³ · len q)` operations in `F`.
The statement is taken under `0 < len (#F)`, the same chapter encoding as the core cost
lemma, which excludes the trivial cardinalities `0` and `1`. -/
theorem prop_20_2_2_worstCase_isBigO (F : Type u) [Field F] [Fintype F]
    (hq : 0 < (Fintype.card F).size) :
    (fun ell : ℕ ↦ (minpolyCost ell (Fintype.card F) ell : ℝ)) =O[atTop]
      (fun ell : ℕ ↦ (ell : ℝ) ^ 3 * ((Fintype.card F).size : ℝ)) :=
  sorry

/-- Proposition 20.2.2 (2): storing a constant number `c` of elements of an extension `E/F`
needs space for `O(ℓ)` elements of `F`, uniformly in every extension-degree bound
`ℓ ≥ [E : F]`. -/
theorem prop_20_2_2_space_isBigO (F : Type u) (E : Type u) [Field F] [Field E] [Algebra F E]
    (c : ℕ) :
    ∀ ell : ℕ, Module.finrank F E ≤ ell →
      (fun _ : ℕ ↦ elemSpace c (Module.finrank F E)) =O[atTop]
        (fun ell : ℕ ↦ (ell : ℝ)) :=
  sorry

end MinpolyFrobenius

end


@[expose] public section
open Polynomial ANTLocal.Computation

namespace MinpolyFrobenius

/-- Generate each conjugate by modular powering, multiply its contribution
into the running product at ξ, and stop when the initial residue returns.
The field store holds a constant number of length-ell coordinate vectors. -/
theorem minpoly_frobenius_field_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f a : F[X]),
        f.Monic → Irreducible f → a.degree < f.degree →
        let phi := minpoly F (AdjoinRoot.mk f a)
        ∃ out : FieldRAM.Output F, polynomialOutput out phi ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f,a]) out
            (C*f.natDegree^3*Nat.size (Fintype.card F)) (C*(f.natDegree+1)) := by sorry

/-- The extra bit-length factor is constant for fixed q and increases with
q in the displayed cubic operation bound. -/
theorem minpoly_frobenius_to_cubic_budget (ell q : ℕ) (h : 0 < ell) :
    ((ell : ℝ)^3 * Nat.size q) / (ell : ℝ)^3 = (Nat.size q : ℝ) := by sorry

/-- Output-sensitive streaming cost before replacing k by the ambient degree. -/
theorem minpoly_frobenius_output_sensitive :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f a : F[X]),
        f.Monic → Irreducible f → a.degree < f.degree →
        let phi := minpoly F (AdjoinRoot.mk f a)
        ∃ out : FieldRAM.Output F, polynomialOutput out phi ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f,a]) out
            (C*phi.natDegree*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)) := by sorry
end MinpolyFrobenius
