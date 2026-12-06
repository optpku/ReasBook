/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.RatFunc.Basic
@[expose] public section
namespace ANTLocal.Ch16
open Polynomial
noncomputable def rationalMod {F : Type*} [Field F] (h g f : F[X]) : F[X] := by
  classical
  exact (h * EuclideanDomain.gcdA g f *
    C (EuclideanDomain.gcd g f).leadingCoeff⁻¹) % f
theorem rationalMod_spec {F : Type*} [Field F] (h g f : F[X])
    (hf : f ≠ 0) (hg : g ≠ 0) (hcop : IsCoprime g f) :
    f ∣ g * rationalMod h g f - h ∧ (rationalMod h g f).degree < f.degree ∧
      ∀ z : F[X], f ∣ g * z - h → z.degree < f.degree → z = rationalMod h g f := by
  sorry
theorem rationalMod_independent_of_fraction {F : Type*} [Field F]
    (h g h' g' f : F[X]) (hf : f ≠ 0) (hg : g ≠ 0) (hg' : g' ≠ 0)
    (hcop : IsCoprime g f) (hcop' : IsCoprime g' f)
    (heq : algebraMap F[X] (RatFunc F) h / algebraMap F[X] (RatFunc F) g =
      algebraMap F[X] (RatFunc F) h' / algebraMap F[X] (RatFunc F) g') :
    rationalMod h g f = rationalMod h' g' f := by
  sorry
end ANTLocal.Ch16
