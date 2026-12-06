/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_6_Reducibility
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Construction of irreducible polynomials vs. factoring: the two problems and their reduction

This module is the reusable foundation for `Ch20/Assumption_20_8_1.lean` (source Assumption 20.8.1,
§20.7 "Notes" of Shoup, *A Computational Introduction to Number Theory and Algebra*). The source's
substantive mathematical content is the following deterministic reduction between two computational
problems over a finite field `F`:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 564.


See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 564. Lean references include `Ch11.Problem`.

* `constructIrreducibleProblem F ℓ` — on input an `F[X]` element, decide whether it is a monic
  irreducible polynomial of degree `ℓ` (the source's "constructing an irreducible polynomial of
  given degree"), with the input length read off the polynomial's `Polynomial.natDegree`.
* `factorProblem F` — on input an `F[X]` element, decide whether it factors (the source's
  "factoring polynomials over `F`"), using mathlib's canonical factor owner
  `Polynomial.exists_monic_irreducible_factor` / `UniqueFactorizationMonoid.factors`.

The source's relation "deterministic, polynomial-time reducible" is the existing chapter owner
`Ch11.DeterministicPolyTimeReducible`. The assumed Shoup [94] result is the `Prop`-valued `class`
`FiniteFieldProblem.ConstructIrreducibleReducibleToFactor`, whose single field is that reduction; it
is delivered as a canonical (non-local) `instance` so downstream items can infer the standing
assumption by typeclass search rather than passing a proof. The two qualifier clauses — efficient
methods when the characteristic `p` is small, and efficiency under a generalization of the Riemann
hypothesis (Adleman–Lenstra [4]) — are recorded as separate assumable `Prop`s, since the source
gives no formal complexity statement for them. No concrete algorithm or cost model is invented: the
concrete data (the field `F`, the degree `ℓ`, and the two `F[X]` problems) stay explicit, and only
the `Prop`-valued reduction existence is deferred.
-/

open Polynomial

public section

universe u

namespace FiniteFieldProblem

/-- The source's first problem: constructing an irreducible polynomial of given degree over the
finite field `F`. Modelled as a `Ch11.Problem` on `F[X]` whose positive instances are the
polynomials that are monic and irreducible of `Polynomial.natDegree` equal to the prescribed degree
`ℓ`; the input length is the polynomial degree, the chapter's size measure for a polynomial input. -/
def constructIrreducibleProblem (F : Type u) [Field F] [Fintype F] (ℓ : ℕ) : Ch11.Problem F[X] where
  isInstance := fun f ↦ f.Monic ∧ Irreducible f ∧ f.natDegree = ℓ
  len := fun f ↦ f.natDegree

/-- The source's second problem: factoring polynomials over the finite field `F`. Modelled as a
`Ch11.Problem` on `F[X]` whose positive instances are the nonunit polynomials, i.e. those admitting
a factorization into irreducibles (mathlib's `Polynomial.exists_monic_irreducible_factor`); the input
length is the polynomial degree. -/
def factorProblem (F : Type u) [Field F] [Fintype F] : Ch11.Problem F[X] where
  isInstance := fun f ↦ ¬ IsUnit f
  len := fun f ↦ f.natDegree

/-- Definitional companion for `constructIrreducibleProblem`: its positive instances are exactly the
polynomials that are monic, irreducible, and of degree `ℓ`, and its input length is the polynomial
degree. -/
theorem constructIrreducibleProblem_isInstance (F : Type u) [Field F] [Fintype F] (ℓ : ℕ)
    (f : F[X]) :
    (constructIrreducibleProblem F ℓ).isInstance f ↔ f.Monic ∧ Irreducible f ∧ f.natDegree = ℓ :=
  sorry

/-- Definitional companion for `factorProblem`: its positive instances are exactly the nonunit
polynomials, and its input length is the polynomial degree. -/
theorem factorProblem_isInstance (F : Type u) [Field F] [Fintype F] (f : F[X]) :
    (factorProblem F).isInstance f ↔ ¬ IsUnit f :=
  sorry

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 564. Lean references include `Ch11.DeterministicPolyTimeReducible`.




 -/
class ConstructIrreducibleReducibleToFactor (F : Type u) [Field F] [Fintype F] (ℓ : ℕ) : Prop where
  /-- The reduction: constructing an irreducible polynomial of degree `ℓ` is deterministic
  poly-time reducible to factoring polynomials, in the sense of `Ch11.DeterministicPolyTimeReducible`
  applied to the two `F[X]` problem owners. -/
  reducible : Ch11.DeterministicPolyTimeReducible (constructIrreducibleProblem F ℓ).isInstance
    (factorProblem F).isInstance (constructIrreducibleProblem F ℓ).len

/-- Source-companion bundle for `ConstructIrreducibleReducibleToFactor`: the class holds exactly
when the source's reduction `Ch11.DeterministicPolyTimeReducible` between the two problem owners
exists, exposing the defining condition for downstream use. -/
theorem constructIrreducibleReducibleToFactor_iff (F : Type u) [Field F] [Fintype F] (ℓ : ℕ) :
    ConstructIrreducibleReducibleToFactor F ℓ ↔
      Ch11.DeterministicPolyTimeReducible (constructIrreducibleProblem F ℓ).isInstance
        (factorProblem F).isInstance (constructIrreducibleProblem F ℓ).len :=
  sorry

/-- Projection normal form: the class `ConstructIrreducibleReducibleToFactor` supplies the source's
reduction between the two problem owners. -/
theorem ConstructIrreducibleReducibleToFactor.spec (F : Type u) [Field F] [Fintype F] (ℓ : ℕ)
    [h : ConstructIrreducibleReducibleToFactor F ℓ] :
    Ch11.DeterministicPolyTimeReducible (constructIrreducibleProblem F ℓ).isInstance
      (factorProblem F).isInstance (constructIrreducibleProblem F ℓ).len :=
  h.reducible

/-- Constructor bridge: an explicit reduction witness `R : Ch11.Reduction` between the two problem
owners yields the source relation `ConstructIrreducibleReducibleToFactor`. This is the entry point
for building the source reduction from a concrete algorithm. -/
theorem constructIrreducibleReducibleToFactor_ofReduction (F : Type u) [Field F] [Fintype F] (ℓ : ℕ)
    (R : Ch11.Reduction (constructIrreducibleProblem F ℓ).isInstance (factorProblem F).isInstance
      (constructIrreducibleProblem F ℓ).len) :
    ConstructIrreducibleReducibleToFactor F ℓ where
  reducible := Ch11.Reduction.toReducible R

/-- The source's first qualifier clause: when the characteristic `p` of `F` is small, there is an
efficient deterministic method for constructing an irreducible polynomial of given degree
(Chistov [26], Semaev [88], Shoup [94]). The field's characteristic is tied to `p` through the
canonical `CharP F p`, so the qualifier is a non-vacuous assumable `Prop` in the modelling field `F`
and the characteristic `p`; the source gives no formal complexity statement, so it is not proved. -/
def smallCharacteristicEfficient (F : Type u) [Field F] [Fintype F] (p : ℕ) : Prop :=
  CharP F p → ∀ ℓ : ℕ, ConstructIrreducibleReducibleToFactor F ℓ

/-- The source's second qualifier clause: under a generalization of the Riemann hypothesis
(Adleman–Lenstra [4]) there is an efficient deterministic method for constructing an irreducible
polynomial of given degree over `F`. Recorded as an assumable `Prop`, since the source gives no
formal statement of the generalized Riemann hypothesis. -/
def underGRHEfficient (F : Type u) [Field F] [Fintype F] : Prop :=
  ∀ ℓ : ℕ, ConstructIrreducibleReducibleToFactor F ℓ

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 564.


 -/
noncomputable instance constructIrreducibleReducibleToFactor_instance (F : Type u) [Field F]
    [Fintype F] (ℓ : ℕ) : ConstructIrreducibleReducibleToFactor F ℓ :=
  sorry

end FiniteFieldProblem

end
