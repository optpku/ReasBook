/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Counting monic irreducible polynomials of a fixed degree

For a finite field `F` and a natural number `ℓ`, the monic polynomials in `F[X]` of degree
exactly `ℓ` are finite, hence so are the irreducible ones among them. This module provides
those finiteness instances and the count `Polynomial.numberOfMonicIrreducibles F ℓ` of monic
irreducible polynomials of degree `ℓ`, together with its `Fintype.card` form and a
characterization of its positivity.
-/

@[expose] public section

universe u

open Polynomial

namespace Polynomial

/-- The monic polynomials over a finite semiring `F` of degree exactly `ℓ` inject
into the coefficient vectors `Fin (ℓ + 1) → F`, so they form a finite type. -/
noncomputable instance fintypeMonicDegreeEq (F : Type u) [Semiring F] [Fintype F] (ℓ : ℕ) :
    Fintype (MonicDegreeEq F ℓ) :=
  Fintype.ofInjective (fun p => (fun i : Fin (ℓ + 1) => p.1.coeff i)) (by
    intro a b h
    ext n
    rcases Nat.lt_or_ge n (ℓ + 1) with hn | hn
    · exact congrFun h ⟨n, hn⟩
    · rw [MonicDegreeEq.coeff_of_ge a n (by omega), MonicDegreeEq.coeff_of_ge b n (by omega),
        if_neg (by omega)])

/-- The monic irreducible polynomials over a finite semiring `F` of degree exactly
`ℓ` form a finite type. -/
noncomputable instance fintypeIrreducibleMonicDegreeEq (F : Type u) [Semiring F] [Fintype F]
    (ℓ : ℕ) : Fintype {g : MonicDegreeEq F ℓ // Irreducible g.1} :=
  Fintype.ofInjective (fun g => (⟨g.1.1, g.1.2⟩ : MonicDegreeEq F ℓ)) (by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg Subtype.val h)))

/-- The monic polynomials over a finite semiring `F` of degree exactly `ℓ` are in
bijection with the coefficient vectors `Fin ℓ → F` (the lower coefficients of a monic
polynomial of degree `< ℓ` are zero), so there are `q ^ ℓ` of them. This is the denominator
`Fintype.card (MonicDegreeEq F ℓ) = q ^ ℓ` of the density statements for `Π_F(ℓ)`. -/
theorem cardMonicDegreeEq (F : Type u) [Semiring F] [Fintype F] (ℓ : ℕ) :
    Fintype.card (MonicDegreeEq F ℓ) = Fintype.card F ^ ℓ :=
  sorry

/-- `Π_F(ℓ)`: the number of monic irreducible polynomials of degree `ℓ` over the field
`F`, i.e. the cardinality of the type of irreducible elements of `MonicDegreeEq F ℓ`.
At `ℓ = 0` the count is `0`. -/
noncomputable def numberOfMonicIrreducibles (F : Type u) [Field F] (ℓ : ℕ) : ℕ :=
  Nat.card {g : MonicDegreeEq F ℓ // Irreducible g.1}

/-- Over a finite field `F`, the number of monic irreducible polynomials of degree `ℓ`
equals the `Fintype.card` of the irreducible elements of `MonicDegreeEq F ℓ`. -/
theorem numberOfMonicIrreducibles_eq_fintype_card (F : Type u) [Field F] [Fintype F] (ℓ : ℕ) :
    numberOfMonicIrreducibles F ℓ = Fintype.card {g : MonicDegreeEq F ℓ // Irreducible g.1} :=
  sorry

/-- The number of monic irreducible polynomials of degree `ℓ` over a field `F` is positive
if and only if `F[X]` has a monic irreducible polynomial of degree `ℓ`. -/
theorem numberOfMonicIrreducibles_pos_iff (F : Type u) [Field F] (ℓ : ℕ) :
    0 < numberOfMonicIrreducibles F ℓ ↔
      ∃ f : F[X], f.Monic ∧ f.natDegree = ℓ ∧ Irreducible f :=
  sorry

end Polynomial

end
