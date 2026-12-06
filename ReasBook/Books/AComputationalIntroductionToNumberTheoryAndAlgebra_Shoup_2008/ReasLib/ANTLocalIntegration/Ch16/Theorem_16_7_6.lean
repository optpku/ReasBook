/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Theorem 16.7.6: infinitely many monic irreducible polynomials

"A computational introduction to number theory and algebra", §16.3 (*Unique factorization of
polynomials*), source numbering `Theorem 16.16`:

> There are infinitely many monic irreducible polynomials in `F[X]`.

The theorem applies to every field, finite or infinite. The adjacent remark gives the
monic linear polynomials as a shorter argument when the field is infinite.
-/

open Polynomial Set

public section

/-- Theorem 16.7.6: there are infinitely many nonconstant monic irreducible polynomials in
`F[X]` when the field `F` is infinite. The monic linear polynomials supply an infinite family. -/
theorem Polynomial.infinite_monic_irreducible {F : Type u} [Field F] [Infinite F] :
    {p : Polynomial F | p.Monic ∧ Irreducible p ∧ 0 < p.natDegree}.Infinite := by
  let linear : F → F[X] := fun a => X - C a
  have injective : Function.Injective linear := by
    intro a b hab
    have h : -(a : F) = -b := by
      simpa [linear, coeff_sub] using congrArg (fun q : F[X] => q.coeff 0) hab
    exact neg_injective h
  apply (Set.infinite_range_of_injective injective).mono
  rintro p ⟨a, rfl⟩
  exact ⟨monic_X_sub_C a, irreducible_X_sub_C a, by simp [linear]⟩

/-- Theorem 16.16 (PDF p. 451), including finite coefficient fields. -/
theorem Polynomial.infinite_monic_irreducible_any_field {F : Type u} [Field F] :
    {p : Polynomial F | p.Monic ∧ Irreducible p ∧ 0 < p.natDegree}.Infinite := by
  classical
  intro finitePolys
  let s := finitePolys.toFinset
  let g : F[X] := X * ∏ p ∈ s, p
  have productMonic : (∏ p ∈ s, p).Monic :=
    monic_prod_of_monic s id (fun p hp => (finitePolys.mem_toFinset.mp hp).1)
  have degreePositive : 0 < g.natDegree := by
    change 0 < (X * ∏ p ∈ s, p).natDegree
    rw [natDegree_mul X_ne_zero productMonic.ne_zero, natDegree_X]
    omega
  have plusOneDegreePositive : 0 < (g + 1).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using degreePositive)]
    exact degreePositive
  obtain ⟨p, monic, irreducible, dividesPlusOne⟩ :=
    exists_monic_irreducible_factor (g + 1)
      (not_isUnit_of_natDegree_pos _ plusOneDegreePositive)
  have inFinset : p ∈ s := finitePolys.mem_toFinset.mpr
    ⟨monic, irreducible, natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible irreducible)⟩
  have dividesProduct : p ∣ g := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id inFinset) X
  have dividesOne := dvd_sub dividesPlusOne dividesProduct
  rw [add_sub_cancel_left] at dividesOne
  exact irreducible.not_isUnit (isUnit_of_dvd_one dividesOne)

/-- Membership companion to Theorem 16.7.6: every monic polynomial of degree one over a field
lies in the nonconstant monic irreducible set. -/
theorem Polynomial.monic_irreducible_of_degree_eq_one {F : Type u} [Field F] {p : Polynomial F}
    (hp : p.degree = 1) (hm : p.Monic) : p.Monic ∧ Irreducible p ∧ 0 < p.natDegree := by
  exact ⟨hm, hm.irreducible_of_degree_eq_one hp,
    natDegree_pos_iff_degree_pos.mpr (by simp [hp])⟩

end
