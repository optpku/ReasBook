/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_2

open Finset

/-!
# Definition 1.3.5: common multiples of a finite family of integers

The source (Section 1.3, "Some consequences of unique factorization") generalizes the common
multiple and the least common multiple from two integers to a finite family `a₁, …, a_k`. For a
finite index set `s` and a family `a : ι → ℤ` indexed by `s`, an integer `m` is a *common multiple*
of the family when `a i ∣ m` for every `i ∈ s`; it is the *least common multiple* when `m` is
nonnegative and divides every common multiple of the family.

The predicates `Int.IsCommonMultipleOf` and `Int.IsLeastCommonMultipleOf` are the family-level
owners behind Definition 1.3.5. They specialize to the two-argument owners `Int.IsCommonMultiple`
and `Int.IsLeastCommonMultiple` of `Ch1.Definition_1_3_2` on two-element families, and they are
bridged to the canonical normalized value `Finset.lcm` in `Ch1.Definition_1_3_5`.
-/

public section

namespace Int

/-- Definition 1.3.5: `m` is a common multiple of the finite family `a` indexed by `s` when
`a i ∣ m` for every `i ∈ s`. -/
structure IsCommonMultipleOf {ι : Type u} (s : Finset ι) (a : ι → ℤ) (m : ℤ) : Prop where
  /-- Every member of the family divides `m`. -/
  h_dvd : ∀ i ∈ s, a i ∣ m

/-- Construction of `Int.IsCommonMultipleOf` from the divisibility of every member of the family. -/
theorem IsCommonMultipleOf.ofDvd {ι : Type u} (s : Finset ι) (a : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, a i ∣ m) : IsCommonMultipleOf s a m where
  h_dvd := h

/-- Unfolding specification of `Int.IsCommonMultipleOf`: `m` is a common multiple of the family `a`
on `s` exactly when `a i ∣ m` for every `i ∈ s`. -/
theorem isCommonMultipleOf_iff {ι : Type u} (s : Finset ι) (a : ι → ℤ) (m : ℤ) :
    IsCommonMultipleOf s a m ↔ ∀ i ∈ s, a i ∣ m := sorry

/-- Clause projection of `Int.IsCommonMultipleOf`: a common multiple of the family is divisible by
every member of the family. -/
theorem IsCommonMultipleOf.dvd {ι : Type u} {s : Finset ι} {a : ι → ℤ} {m : ℤ}
    (h : IsCommonMultipleOf s a m) {i : ι} (hi : i ∈ s) : a i ∣ m := sorry

/-- Definition 1.3.5: `m` is the least common multiple of the finite family `a` indexed by `s` when
`m` is nonnegative and divides every common multiple of the family. -/
structure IsLeastCommonMultipleOf {ι : Type u} (s : Finset ι) (a : ι → ℤ) (m : ℤ) : Prop where
  /-- The least common multiple is nonnegative. -/
  h_nonneg : 0 ≤ m
  /-- The least common multiple divides every common multiple of the family. -/
  h_dvd : ∀ n : ℤ, IsCommonMultipleOf s a n → m ∣ n

/-- Construction of `Int.IsLeastCommonMultipleOf` from nonnegativity and the divisibility of every
common multiple of the family. -/
theorem IsLeastCommonMultipleOf.ofConditions {ι : Type u} (s : Finset ι) (a : ι → ℤ) (m : ℤ)
    (h0 : 0 ≤ m) (hd : ∀ n : ℤ, IsCommonMultipleOf s a n → m ∣ n) :
    IsLeastCommonMultipleOf s a m where
  h_nonneg := h0
  h_dvd := hd

/-- Unfolding specification of `Int.IsLeastCommonMultipleOf`: `m` is the least common multiple of
the family `a` on `s` exactly when `m` is nonnegative and `m` divides every common multiple of the
family. -/
theorem isLeastCommonMultipleOf_iff {ι : Type u} (s : Finset ι) (a : ι → ℤ) (m : ℤ) :
    IsLeastCommonMultipleOf s a m ↔
      0 ≤ m ∧ ∀ n : ℤ, IsCommonMultipleOf s a n → m ∣ n := sorry

/-- Source specification of `Int.IsLeastCommonMultipleOf`: a least common multiple of the family is
a common multiple whose divisibility relation to the other common multiples is reversed. -/
theorem isLeastCommonMultipleOf_iff_nonneg_and_dvd_common_multiples {ι : Type u}
    (s : Finset ι) (a : ι → ℤ) (m : ℤ) :
    IsLeastCommonMultipleOf s a m ↔
      0 ≤ m ∧ IsCommonMultipleOf s a m ∧ ∀ n : ℤ, IsCommonMultipleOf s a n → m ∣ n := sorry

/-- Clause projection of `Int.IsLeastCommonMultipleOf`: a least common multiple of the family is
nonnegative. -/
theorem IsLeastCommonMultipleOf.nonneg {ι : Type u} {s : Finset ι} {a : ι → ℤ} {m : ℤ}
    (h : IsLeastCommonMultipleOf s a m) : 0 ≤ m := sorry

/-- Every member of the family divides a least common multiple of the family. -/
theorem IsLeastCommonMultipleOf.dvd_mem {ι : Type u} {s : Finset ι} {a : ι → ℤ} {m : ℤ}
    (h : IsLeastCommonMultipleOf s a m) {i : ι} (hi : i ∈ s) : a i ∣ m := sorry

/-- A least common multiple of the family is a common multiple of the family. -/
theorem IsLeastCommonMultipleOf.isCommonMultiple {ι : Type u} {s : Finset ι} {a : ι → ℤ}
    {m : ℤ} (h : IsLeastCommonMultipleOf s a m) : IsCommonMultipleOf s a m := sorry

/-- The maximality clause of `Int.IsLeastCommonMultipleOf`: a least common multiple `m` of the
family divides every common multiple `n` of the family. -/
theorem IsLeastCommonMultipleOf.dvd_of_isCommonMultiple {ι : Type u} {s : Finset ι}
    {a : ι → ℤ} {m : ℤ} (h : IsLeastCommonMultipleOf s a m) {n : ℤ}
    (hn : IsCommonMultipleOf s a n) : m ∣ n := sorry

end Int

end
