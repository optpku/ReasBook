/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Example 16.10.2

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 461.





The quotient `F[X] / (f)` is `AdjoinRoot f`, the class `ξ = [X]_f` is `AdjoinRoot.root f`, the
degree `ℓ` is `f.natDegree`, and `(E : F)` is `Module.finrank F (AdjoinRoot f)`. The extension
field structure on `AdjoinRoot f` is mathlib's `AdjoinRoot.instField`, available under
`Fact (Irreducible f)`; the private helper `irreducibleFact` derives it from an explicit
irreducibility hypothesis for proof-side use. The closing sentence about splitting fields
motivates the next theorem and is not formalized here.
-/

@[expose] public section

universe u

open Polynomial

namespace Ch16

/- The `Fact (Irreducible f)` needed by `AdjoinRoot.instField`, obtained from an explicit
irreducibility hypothesis; used only as proof-side `haveI` plumbing. -/
private theorem irreducibleFact {F : Type u} [Field F] {f : F[X]} (hirr : Irreducible f) :
    Fact (Irreducible f) :=
  ⟨hirr⟩

/-- Example 16.10.2 (1): for a monic irreducible `f ∈ F[X]`, the element
`ξ = AdjoinRoot.root f` of `E = F[X] / (f)` has minimal polynomial `f` over `F`. -/
theorem example_16_10_2_minpoly_root {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (hirr : Irreducible f) : minpoly F (AdjoinRoot.root f) = f := sorry

/-- Example 16.10.2 (2): the element `ξ = AdjoinRoot.root f` of `F[X] / (f)` is algebraic
over `F` of degree `ℓ = f.natDegree`. -/
theorem example_16_10_2_root_degree {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (hirr : Irreducible f) :
    (minpoly F (AdjoinRoot.root f)).natDegree = f.natDegree := sorry

/-- Example 16.10.2 (3): for a monic `f ∈ F[X]`, the quotient `E = F[X] / (f)` is finite
over `F`. -/
theorem example_16_10_2_finite {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (hirr : Irreducible f) : Module.Finite F (AdjoinRoot f) := sorry

/-- Example 16.10.2 (4): for a monic irreducible `f ∈ F[X]`, the extension `E = F[X] / (f)`
has degree `(E : F) = ℓ`, where `ℓ = f.natDegree`. -/
theorem example_16_10_2_finrank {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (hirr : Irreducible f) : Module.finrank F (AdjoinRoot f) = f.natDegree := sorry

/-- Example 16.10.2 (5): for a monic irreducible `f ∈ F[X]`, the extension field
`E = F[X] / (f)` is an algebraic extension of `F`: every `α ∈ E` is algebraic over `F`. -/
theorem example_16_10_2_algebraic {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (hirr : Irreducible f) : Algebra.IsAlgebraic F (AdjoinRoot f) := sorry

/-- Example 16.10.2 (6): for a monic irreducible `f ∈ F[X]`, every `α ∈ E = F[X] / (f)` has
degree over `F` dividing `ℓ = f.natDegree`. -/
theorem example_16_10_2_minpoly_natDegree_dvd {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (hirr : Irreducible f) (α : AdjoinRoot f) :
    (minpoly F α).natDegree ∣ f.natDegree := sorry


/-- The quotient is a field with the canonical embedding of the coefficient
field, and its root generates the whole quotient algebra (PDF pp. 460–461). -/
theorem example_16_10_2_field_and_generation {F : Type u} [Field F] (f : F[X])
    (hf : f.Monic) (hirr : Irreducible f) :
    IsField (AdjoinRoot f) ∧ Function.Injective (algebraMap F (AdjoinRoot f)) ∧
      Algebra.adjoin F ({AdjoinRoot.root f} : Set (AdjoinRoot f)) = ⊤ := sorry

end Ch16
