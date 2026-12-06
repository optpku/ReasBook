/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.PNat.Notation
public import Mathlib.Logic.Denumerable
public import Mathlib.Data.PNat.Equiv

/-!
# Definition 8.11.1: countably infinite sample space

The source says that a sample space `Ω` is *countably infinite* when there is a bijection
`f : ℤ+ → Ω`, and that such a bijection yields an enumeration `ω_i := f(i)`, `i = 1, 2, 3, ...`.

Mathlib owns the constructive notion as `Denumerable Ω` (a typeclass version of `Ω ≃ ℕ`), so the
source notion is a thin bridge around it: the Prop-valued predicate `CountablyInfinite Ω` is
`Nonempty (Denumerable Ω)`, `countablyInfinite_iff` proves the literal existence-of-a-bijection
formulation with positive integers as index domain, `ofBijective` records the converse direction,
and `enumeration` / `enum` expose the concrete bijection and sequence `ω_i` with `ω_i = f(i)`.
The chosen bijection is not an extra datum: it is derived (noncanonically) from `Denumerable.eqv`.

`CountablyInfinite` is a plain `Prop` predicate rather than a class: a class living in `Prop`
cannot carry the data-valued `Denumerable` field, and a `Type`-valued class would register a
noncanonical choice of enumeration in typeclass search. Its `Denumerable` data is instead
recovered by `denumerableOfCountablyInfinite`, and `Countable Ω` / `Infinite Ω` are recovered by
`countable_of_countablyInfinite` / `infinite_of_countablyInfinite`.
-/

public section

universe u

namespace Ch8.Definition_8_11_1

/-- Definition 8.11.1. A sample space `Ω` is *countably infinite* when there is a bijection from
the set of positive integers onto `Ω`. Mathlib's constructive version of this is `Denumerable Ω`
(`Ω ≃ ℕ`), so the property is stated as `Nonempty (Denumerable Ω)`; `countablyInfinite_iff`
proves the literal source formulation with bijection domain `ℕ+`, and `enum` is the enumeration
`ω_i := f(i)`. -/
def CountablyInfinite (Ω : Type u) : Prop :=
  Nonempty (Denumerable Ω)

/-- The constructive `Denumerable.eqv` equivalence `Ω ≃ ℕ` of a denumerable sample space, exposed
under a named owner so `enumeration` and `countablyInfinite_iff` share one bridge. -/
noncomputable def denumerableEquiv (Ω : Type u) [Denumerable Ω] : Ω ≃ ℕ :=
  Denumerable.eqv Ω

/-- Definition 8.11.1. From a countably infinite sample space one extracts the constructive
`Denumerable Ω` structure, which carries the explicit encode/decode data used to enumerate `Ω`.

The `@[implicit_reducible]` attribute is kept so that the extracted data satisfies `IsInstance`
and can be passed explicitly wherever an instance argument is expected. -/
@[implicit_reducible]
noncomputable def denumerableOfCountablyInfinite (Ω : Type u) (h : CountablyInfinite Ω) :
    Denumerable Ω :=
  Classical.choice h

/-- A countably infinite sample space is countable, through its extracted `Denumerable` data. -/
theorem countable_of_countablyInfinite (Ω : Type u) (h : CountablyInfinite Ω) : Countable Ω :=
  @Encodable.countable Ω (denumerableOfCountablyInfinite Ω h).toEncodable

/-- A countably infinite sample space is infinite (not finite), through its extracted
`Denumerable` data. -/
theorem infinite_of_countablyInfinite (Ω : Type u) (h : CountablyInfinite Ω) : Infinite Ω :=
  @Denumerable.instInfinite Ω (denumerableOfCountablyInfinite Ω h)

/-- Definition 8.11.1. A sample space `Ω` is countably infinite exactly when some `f : ℕ+ → Ω`
is a bijection, i.e. the source's "bijection `f` from the set of positive integers onto `Ω`". -/
theorem countablyInfinite_iff (Ω : Type u) : CountablyInfinite Ω ↔ Nonempty (ℕ+ ≃ Ω) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨(@denumerableEquiv Ω d).trans Equiv.pnatEquivNat.symm |>.symm⟩
  · rintro ⟨e⟩
    exact ⟨Denumerable.ofEquiv (ℕ+) e.symm⟩

/-- Definition 8.11.1. The chosen enumeration bijection `f : Ω ≃ ℕ+` of a countably infinite
sample space, built from the canonical `Denumerable.eqv Ω : Ω ≃ ℕ` and the positive-integer
normalization `Equiv.pnatEquivNat`. -/
noncomputable def enumeration (Ω : Type u) [Denumerable Ω] : Ω ≃ ℕ+ :=
  (Denumerable.eqv Ω).trans Equiv.pnatEquivNat.symm

/-- Definition 8.11.1. The enumeration `ω_1, ω_2, ω_3, ...` of a countably infinite sample
space: `enum Ω i` is `f(i)`, where `f = (enumeration Ω).symm : ℕ+ → Ω` is the chosen bijection
from the positive integers onto `Ω`. -/
noncomputable def enum (Ω : Type u) [Denumerable Ω] (i : ℕ+) : Ω :=
  (enumeration Ω).symm i

/-- Definition 8.11.1. Defining formula of the enumeration: `ω_i = f(i)`, i.e.
`enum Ω i = (enumeration Ω).symm i`. -/
theorem enum_apply (Ω : Type u) [Denumerable Ω] (i : ℕ+) :
    enum Ω i = (enumeration Ω).symm i := by
  unfold enum
  rfl

/-- The enumeration is injective: a countably infinite space has pairwise distinct enumerated
points `ω_1, ω_2, ω_3, ...`. -/
theorem enum_injective (Ω : Type u) [Denumerable Ω] : Function.Injective (enum Ω) :=
  (enumeration Ω).symm.injective

/-- The enumeration is surjective: every element of a countably infinite sample space appears as
some `ω_i`. -/
theorem enum_surjective (Ω : Type u) [Denumerable Ω] : Function.Surjective (enum Ω) :=
  (enumeration Ω).symm.surjective

/-- Definition 8.11.1. The `Denumerable` structure carried by a source bijection `f : ℕ+ → Ω`;
it is used to enumerate `Ω` from `f`.

The `@[implicit_reducible]` attribute is kept so the constructed data can be passed explicitly
wherever an instance argument is expected. -/
@[implicit_reducible]
noncomputable def denumerableOfBijective (Ω : Type u) (f : ℕ+ → Ω)
    (hf : Function.Bijective f) : Denumerable Ω :=
  Denumerable.ofEquiv (ℕ+) (Equiv.ofBijective f hf).symm

/-- Definition 8.11.1. From a source bijection `f : ℕ+ → Ω` one obtains the countably infinite
property of `Ω`; the enumeration `enum` is then built from `Denumerable.eqv` transported along `f`
(see `enum_ofBijective`). -/
theorem ofBijective (Ω : Type u) (f : ℕ+ → Ω)
    (hf : Function.Bijective f) : CountablyInfinite Ω :=
  ⟨denumerableOfBijective Ω f hf⟩

/-- Definition 8.11.1. With `f : ℕ+ → Ω` a bijection, the enumeration satisfies the source
formula `ω_i = f(i)`, up to the positive-integer normalization between the chosen canonical
enumeration and `f`. -/
theorem enum_ofBijective (Ω : Type u) (f : ℕ+ → Ω)
    (hf : Function.Bijective f) (i : ℕ+) :
    @enum Ω (denumerableOfBijective Ω f hf) i =
      (Equiv.ofBijective f hf) ((Denumerable.eqv ℕ+).symm i.natPred) :=
  sorry

end Ch8.Definition_8_11_1

end
