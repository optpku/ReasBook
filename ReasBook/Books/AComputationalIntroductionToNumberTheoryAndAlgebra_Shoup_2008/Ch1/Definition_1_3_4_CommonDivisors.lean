/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_4

open Finset

/-!
# Definition 1.3.4: common divisors of a finite family of integers

The source (Section 1.3, "Some consequences of unique factorization") generalizes the common
divisor and the greatest common divisor from two integers to a finite family `a₁, …, a_k`. For a
finite index set `s` and a family `a : ι → ℤ` indexed by `s`, an integer `d` is a *common divisor*
of the family when `d ∣ a i` for every `i ∈ s`; it is a *greatest common divisor* when moreover
`d` is nonnegative and every common divisor of the family divides `d`.

The predicates `Int.IsCommonDivisorOf` and `Int.IsGreatestCommonDivisorOf` are the family-level
owners behind Definition 1.3.4. They specialize to the two-argument owners `Int.IsCommonDivisor`
and `Int.IsGreatestCommonDivisor` of `Ch1.Definition_1_2_4` on two-element families, and they are
bridged to the canonical normalized value `Finset.gcd` in `Ch1.Definition_1_3_4`.
-/

public section

namespace Int

/-- Definition 1.3.4: `d` is a common divisor of the finite family `a` indexed by `s` when
`d ∣ a i` for every `i ∈ s`. -/
def IsCommonDivisorOf {ι : Type u} (s : Finset ι) (a : ι → ℤ) (d : ℤ) : Prop :=
  ∀ i ∈ s, d ∣ a i

/-- Unfolding specification of `Int.IsCommonDivisorOf`: `d` is a common divisor of the family `a`
on `s` exactly when `d ∣ a i` for every `i ∈ s`. -/
theorem isCommonDivisorOf_iff {ι : Type u} (s : Finset ι) (a : ι → ℤ) (d : ℤ) :
    IsCommonDivisorOf s a d ↔ ∀ i ∈ s, d ∣ a i := sorry

/-- Clause projection of `Int.IsCommonDivisorOf`: a common divisor of the family divides every
member of the family. -/
theorem IsCommonDivisorOf.dvd {ι : Type u} {s : Finset ι} {a : ι → ℤ} {d : ℤ}
    (h : IsCommonDivisorOf s a d) {i : ι} (hi : i ∈ s) : d ∣ a i := sorry

/-- Definition 1.3.4: `d` is the greatest common divisor of the finite family `a` indexed by `s`
when `d` is nonnegative, is a common divisor of the family, and every common divisor of the family
divides `d`. -/
def IsGreatestCommonDivisorOf {ι : Type u} (s : Finset ι) (a : ι → ℤ) (d : ℤ) : Prop :=
  0 ≤ d ∧ IsCommonDivisorOf s a d ∧ ∀ e : ℤ, IsCommonDivisorOf s a e → e ∣ d

/-- Unfolding specification of `Int.IsGreatestCommonDivisorOf`: `d` is the greatest common divisor
of the family `a` on `s` exactly when `d` is nonnegative, divides every `a i` with `i ∈ s`, and
every common divisor of the family divides `d`. -/
theorem isGreatestCommonDivisorOf_iff {ι : Type u} (s : Finset ι) (a : ι → ℤ) (d : ℤ) :
    IsGreatestCommonDivisorOf s a d ↔
      0 ≤ d ∧ IsCommonDivisorOf s a d ∧ ∀ e : ℤ, IsCommonDivisorOf s a e → e ∣ d := sorry

/-- Clause projection of `Int.IsGreatestCommonDivisorOf`: a greatest common divisor of the family
is nonnegative. -/
theorem IsGreatestCommonDivisorOf.nonneg {ι : Type u} {s : Finset ι} {a : ι → ℤ} {d : ℤ}
    (h : IsGreatestCommonDivisorOf s a d) : 0 ≤ d := sorry

/-- Clause projection of `Int.IsGreatestCommonDivisorOf`: a greatest common divisor of the family
is a common divisor of the family. -/
theorem IsGreatestCommonDivisorOf.isCommonDivisor {ι : Type u} {s : Finset ι} {a : ι → ℤ}
    {d : ℤ} (h : IsGreatestCommonDivisorOf s a d) : IsCommonDivisorOf s a d := sorry

/-- The maximality clause of `Int.IsGreatestCommonDivisorOf`: every common divisor `e` of the
family divides a greatest common divisor `d` of the family. -/
theorem IsGreatestCommonDivisorOf.dvd_of_isCommonDivisor {ι : Type u} {s : Finset ι}
    {a : ι → ℤ} {d : ℤ} (h : IsGreatestCommonDivisorOf s a d) {e : ℤ}
    (he : IsCommonDivisorOf s a e) : e ∣ d := sorry

/-- A greatest common divisor of the family divides every member of the family. -/
theorem IsGreatestCommonDivisorOf.dvd {ι : Type u} {s : Finset ι} {a : ι → ℤ} {d : ℤ}
    (h : IsGreatestCommonDivisorOf s a d) {i : ι} (hi : i ∈ s) : d ∣ a i := sorry

/-- Compatibility with Definition 1.2.4: a common divisor of the two-element family `{i, j}` is
exactly a common divisor of `a i` and `a j`. -/
theorem isCommonDivisorOf_pair_iff {ι : Type u} {a : ι → ℤ} {i j : ι}
    [DecidableEq ι] (hij : i ≠ j) (d : ℤ) :
    IsCommonDivisorOf ({i, j} : Finset ι) a d ↔ IsCommonDivisor d (a i) (a j) := sorry

end Int

end
