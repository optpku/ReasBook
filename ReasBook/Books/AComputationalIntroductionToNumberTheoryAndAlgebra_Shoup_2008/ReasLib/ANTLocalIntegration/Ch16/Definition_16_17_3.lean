/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Basic

/-!
# Definition 16.17.3: greatest common divisors and least common multiples of any number of elements

Source (Shoup, Definition 16.17.3). Just as for `ℤ` and `F[X]`, the notions of greatest common
divisor and least common multiple of two elements of an integral domain `D` generalize to any
number of elements of `D`; the source only introduces the notions here, so this file defines the
family relations and their basic API, without asserting any existence statement.

Translation. The four relations `IsCommonDivisorOf`, `IsGCDOf`, `IsCommonMultipleOf`, `IsLCMOf`
are pointwise divisibility conditions over an ambient `[CommMonoidWithZero α]` — the weakest level
on which `∣` is defined — and are stated for an arbitrary index type `ι`; the source's finite
families are the `[Fintype ι]` case used by the companions involving the concrete finite data.
They presuppose no existence and impose no normalization, so they are meaningful in an arbitrary
integral domain where gcds and lcms need not exist. The two-element owners of
`Definition 16.17.2` (`IsCommonDivisor`, `IsGCD`) are recovered through `isGCDOf_pair_iff`.

"Any number of elements" concretely is realized by `gcdsOf` and `lcmsOf`, the canonical finite
folds `Finset.gcd`/`Finset.lcm` of a `NormalizedGCDMonoid`, available for `ℤ` and `F[X]` through
their mathlib instances; `isGCDOf_gcdsOf` and `isLCMOf_lcmsOf` connect that data to the relations.
-/

public section

namespace Ch16

/-- **Definition 16.17.3 (1)** (common divisors of a family): `d` is a common divisor of the
family `a : ι → D` when `d` divides every `a i`. The source's finite families are the
`[Fintype ι]` case; the pointwise relation needs no finiteness. -/
def IsCommonDivisorOf {α : Type u} [CommMonoidWithZero α] {ι : Type v} (a : ι → α) (d : α) :
    Prop :=
  ∀ i, d ∣ a i

/-- **Definition 16.17.3 (2)** (greatest common divisors of a family): `d` is a common divisor
of the family `a : ι → D` and every common divisor of the family divides `d`. Existence of such a
`d` is not asserted. -/
def IsGCDOf {α : Type u} [CommMonoidWithZero α] {ι : Type v} (a : ι → α) (d : α) : Prop :=
  IsCommonDivisorOf a d ∧ ∀ e : α, IsCommonDivisorOf a e → e ∣ d

/-- **Definition 16.17.3 (3)** (common multiples of a family): `m` is a common multiple of the
family `a : ι → D` when every `a i` divides `m`. The source's finite families are the
`[Fintype ι]` case; the pointwise relation needs no finiteness. -/
def IsCommonMultipleOf {α : Type u} [CommMonoidWithZero α] {ι : Type v} (a : ι → α) (m : α) :
    Prop :=
  ∀ i, a i ∣ m

/-- **Definition 16.17.3 (4)** (least common multiples of a family): `m` is a common multiple of
the family `a : ι → D` and divides every common multiple of the family. Existence of such an `m`
is not asserted. -/
def IsLCMOf {α : Type u} [CommMonoidWithZero α] {ι : Type v} (a : ι → α) (m : α) : Prop :=
  IsCommonMultipleOf a m ∧ ∀ e : α, IsCommonMultipleOf a e → m ∣ e

/-- Introduction rule for `IsCommonDivisorOf` from the pointwise divisibility conditions. -/
theorem IsCommonDivisorOf.mk {α : Type u} [CommMonoidWithZero α] {ι : Type v} {a : ι → α}
    {d : α} (h : ∀ i, d ∣ a i) : IsCommonDivisorOf a d :=
  sorry

/-- Introduction rule for `IsCommonMultipleOf` from the pointwise divisibility conditions. -/
theorem IsCommonMultipleOf.mk {α : Type u} [CommMonoidWithZero α] {ι : Type v} {a : ι → α}
    {m : α} (h : ∀ i, a i ∣ m) : IsCommonMultipleOf a m :=
  sorry

/-- Characterization of `IsCommonDivisorOf`: `d` divides every member of the family exactly when
it is a common divisor of the family. -/
theorem isCommonDivisorOf_iff {α : Type u} [CommMonoidWithZero α] {ι : Type v} (a : ι → α)
    (d : α) : IsCommonDivisorOf a d ↔ ∀ i, d ∣ a i :=
  sorry

/-- Characterization of `IsGCDOf`: `d` divides every member of the family and every common divisor
of the family divides `d`, without asserting existence. -/
theorem isGCDOf_iff {α : Type u} [CommMonoidWithZero α] {ι : Type v} (a : ι → α) (d : α) :
    IsGCDOf a d ↔ (∀ i, d ∣ a i) ∧ ∀ e : α, (∀ i, e ∣ a i) → e ∣ d :=
  sorry

/-- Characterization of `IsCommonMultipleOf`: every member of the family divides `m` exactly
when `m` is a common multiple of the family. -/
theorem isCommonMultipleOf_iff {α : Type u} [CommMonoidWithZero α] {ι : Type v} (a : ι → α)
    (m : α) : IsCommonMultipleOf a m ↔ ∀ i, a i ∣ m :=
  sorry

/-- Characterization of `IsLCMOf`: `m` is a common multiple of the family and divides every
common multiple of the family, without asserting existence. -/
theorem isLCMOf_iff {α : Type u} [CommMonoidWithZero α] {ι : Type v} (a : ι → α) (m : α) :
    IsLCMOf a m ↔ (∀ i, a i ∣ m) ∧ ∀ e : α, (∀ i, a i ∣ e) → m ∣ e :=
  sorry

/-- A greatest common divisor of a family is a common divisor of that family. -/
theorem IsGCDOf.isCommonDivisorOf {α : Type u} [CommMonoidWithZero α] {ι : Type v} {a : ι → α}
    {d : α} (h : IsGCDOf a d) : IsCommonDivisorOf a d :=
  sorry

/-- A greatest common divisor of a family divides every member of the family. -/
theorem IsGCDOf.dvd {α : Type u} [CommMonoidWithZero α] {ι : Type v} {a : ι → α} {d : α}
    (h : IsGCDOf a d) (i : ι) : d ∣ a i :=
  sorry

/-- Every common divisor of a family divides any greatest common divisor of that family. -/
theorem IsGCDOf.dvd_of_commonDivisorOf {α : Type u} [CommMonoidWithZero α] {ι : Type v}
    {a : ι → α} {d e : α} (h : IsGCDOf a d) (he : IsCommonDivisorOf a e) : e ∣ d :=
  sorry

/-- A least common multiple of a family is a common multiple of that family. -/
theorem IsLCMOf.isCommonMultipleOf {α : Type u} [CommMonoidWithZero α] {ι : Type v}
    {a : ι → α} {m : α} (h : IsLCMOf a m) : IsCommonMultipleOf a m :=
  sorry

/-- Every member of a family divides any least common multiple of that family. -/
theorem IsLCMOf.dvd {α : Type u} [CommMonoidWithZero α] {ι : Type v} {a : ι → α} {m : α}
    (h : IsLCMOf a m) (i : ι) : a i ∣ m :=
  sorry

/-- A least common multiple of a family divides every common multiple of that family. -/
theorem IsLCMOf.dvd_of_commonMultipleOf {α : Type u} [CommMonoidWithZero α] {ι : Type v}
    {a : ι → α} {m e : α} (h : IsLCMOf a m) (he : IsCommonMultipleOf a e) : m ∣ e :=
  sorry

section pair

variable {α : Type u} [CommMonoidWithZero α]

/-- The family gcd relation on a two-element family indexed by `Fin 2` is the two-element
relation `IsGCD` of `Definition 16.17.2`. -/
theorem isGCDOf_pair_iff {a b d : α} :
    IsGCDOf (fun i : Fin 2 ↦ if i = 0 then a else b) d ↔ IsGCD a b d :=
  sorry

/-- The family common-divisor relation on a two-element family is the two-element relation
`IsCommonDivisor` of `Definition 16.17.2`. -/
theorem isCommonDivisorOf_pair_iff {a b d : α} :
    IsCommonDivisorOf (fun i : Fin 2 ↦ if i = 0 then a else b) d ↔ IsCommonDivisor a b d :=
  sorry

/-- The family commons-multiple relation on a two-element family says that both entries divide
`m`. -/
theorem isCommonMultipleOf_pair_iff {a b m : α} :
    IsCommonMultipleOf (fun i : Fin 2 ↦ if i = 0 then a else b) m ↔ a ∣ m ∧ b ∣ m :=
  sorry

/-- The family lcm relation on a two-element family indexed by `Fin 2` is the two-element
relation `IsLCMOf` of `Definition 16.17.2`. -/
theorem isLCMOf_pair_iff {a b m : α} :
    IsLCMOf (fun i : Fin 2 ↦ if i = 0 then a else b) m ↔
      IsCommonMultipleOf (fun i : Fin 2 ↦ if i = 0 then a else b) m ∧
        ∀ e : α, IsCommonMultipleOf (fun i : Fin 2 ↦ if i = 0 then a else b) e → m ∣ e :=
  sorry

end pair

/-- In a commutative monoid with zero in which multiplication by a nonzero element cancels on the
left (automatic for an integral domain), greatest common divisors of a family are unique up to
multiplication by units, provided they exist. -/
theorem IsGCDOf.associated {α : Type u} [CommMonoidWithZero α] [IsLeftCancelMulZero α]
    {ι : Type v} {a : ι → α} {d d' : α} (h : IsGCDOf a d) (h' : IsGCDOf a d') :
    Associated d d' :=
  sorry

/-- In a commutative monoid with zero in which multiplication by a nonzero element cancels on the
left (automatic for an integral domain), least common multiples of a family are unique up to
multiplication by units, provided they exist. -/
theorem IsLCMOf.associated {α : Type u} [CommMonoidWithZero α] [IsLeftCancelMulZero α]
    {ι : Type v} {a : ι → α} {m m' : α} (h : IsLCMOf a m) (h' : IsLCMOf a m') :
    Associated m m' :=
  sorry

section fold

variable {R : Type u} [CommMonoidWithZero R] [NormalizedGCDMonoid R] {ι : Type v}

/-- The greatest common divisor of a finite family, as the canonical finite fold `Finset.gcd` of
the gcd operation. This realizes "gcd of any number of elements" as explicit data for a finite
family of a normalized gcd monoid such as `ℤ` or `F[X]`. -/
def gcdsOf [Fintype ι] (a : ι → R) : R :=
  Finset.univ.gcd a

/-- The least common multiple of a finite family, as the canonical finite fold `Finset.lcm` of
the lcm operation. This realizes "lcm of any number of elements" as explicit data for a finite
family of a normalized gcd monoid such as `ℤ` or `F[X]`. -/
def lcmsOf [Fintype ι] (a : ι → R) : R :=
  Finset.univ.lcm a

/-- `gcdsOf a` is the value of the canonical finite gcd fold on `a`. -/
theorem gcdsOf_def [Fintype ι] (a : ι → R) : gcdsOf a = Finset.univ.gcd a :=
  sorry

/-- `lcmsOf a` is the value of the canonical finite lcm fold on `a`. -/
theorem lcmsOf_def [Fintype ι] (a : ι → R) : lcmsOf a = Finset.univ.lcm a :=
  sorry

/-- The canonical finite gcd `gcdsOf a` divides every member of the finite family `a`. -/
theorem gcdsOf_dvd [Fintype ι] (a : ι → R) (i : ι) : gcdsOf a ∣ a i :=
  sorry

/-- Every common divisor of a finite family divides the canonical finite gcd `gcdsOf a`. -/
theorem dvd_gcdsOf [Fintype ι] (a : ι → R) {e : R} (he : ∀ i, e ∣ a i) : e ∣ gcdsOf a :=
  sorry

/-- Every member of a finite family divides the canonical finite lcm `lcmsOf a`. -/
theorem dvd_lcmsOf [Fintype ι] (a : ι → R) (i : ι) : a i ∣ lcmsOf a :=
  sorry

/-- The canonical finite lcm `lcmsOf a` divides every common multiple of the finite family `a`. -/
theorem lcmsOf_dvd [Fintype ι] (a : ι → R) {e : R} (he : ∀ i, a i ∣ e) : lcmsOf a ∣ e :=
  sorry

/-- The canonical finite gcd `gcdsOf a` is a greatest common divisor of the finite family `a`. -/
theorem isGCDOf_gcdsOf [Fintype ι] (a : ι → R) : IsGCDOf a (gcdsOf a) :=
  sorry

/-- The canonical finite lcm `lcmsOf a` is a least common multiple of the finite family `a`. -/
theorem isLCMOf_lcmsOf [Fintype ι] (a : ι → R) : IsLCMOf a (lcmsOf a) :=
  sorry

/-- For a finite family in a normalized gcd monoid, a supplied `d` is a greatest common divisor
of the family exactly when it is associated to the canonical fold `gcdsOf a`. -/
theorem isGCDOf_iff_associated_gcdsOf [Fintype ι] (a : ι → R) (d : R) :
    IsGCDOf a d ↔ Associated d (gcdsOf a) :=
  sorry

/-- For a finite family in a normalized gcd monoid, a supplied `m` is a least common multiple
of the family exactly when it is associated to the canonical fold `lcmsOf a`. -/
theorem isLCMOf_iff_associated_lcmsOf [Fintype ι] (a : ι → R) (m : R) :
    IsLCMOf a m ↔ Associated m (lcmsOf a) :=
  sorry

end fold

end Ch16
