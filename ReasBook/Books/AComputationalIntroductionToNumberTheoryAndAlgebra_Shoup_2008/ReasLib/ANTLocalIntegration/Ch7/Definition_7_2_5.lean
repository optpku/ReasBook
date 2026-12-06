/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Definition 7.2.5: subfields and extension fields

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 193.




Translation: the source's "subfield of `F`" is mathlib's canonical bundled owner `Subfield F`, which
extends `Subring F` with closure under `⁻¹`. The source's two clauses are recovered through the
canonical construction `Subring.toSubfield` with its real inverse-closure argument: its underlying
subring is `Subfield.toSubring`, its carrier is unchanged, and it is itself a field through the
canonical instance `Subfield.toField`. Mathlib has no separate "extension field" owner — an
extension of `F'` is the inclusion ring hom `Subfield.subtype s : s →+* F`, which is injective —
so the textbook relation is recovered through that bridge rather than a competing bundled owner.
-/

public section

universe u

namespace Ch7

/-- Definition 7.2.5 (1): a subring `r` of a field `F` is the underlying subring of a subfield of
`F` exactly when it is closed under inverses; the witnessing subfield is the canonical
construction `Subring.toSubfield r h`. This is the source's clause "`F'` is a subring of `F` and
`F'` is itself a field": the subring `r` supplies the additive and multiplicative closure laws,
and inverse closure inside `r` is what makes it itself a field. -/
theorem def_7_2_5_subfield_iff {F : Type u} [Field F] (r : Subring F) :
    (∃ S : Subfield F, S.toSubring = r) ↔ ∀ x ∈ r, x⁻¹ ∈ r :=
  sorry

/-- Definition 7.2.5 (2): `F` is an extension field of the subfield `F'` when `F'` is a subfield
`S : Subfield F` of `F`; the canonical witness is the inclusion ring hom
`Subfield.subtype S : S →+* F`, whose underlying map is the identity on elements, and it is
injective. This states the source's "`F` is an extension field of `F'`" clause through the
canonical inclusion embedding rather than a new owner. -/
theorem def_7_2_5_extension_subtype_injective {F : Type u} [Field F] (S : Subfield F) :
    Function.Injective (Subfield.subtype S) :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Definition 7.2.5, plus the source-facing bridge declarations.
#check @Subfield
#check @Subfield.toSubring
#check @Subfield.toField
#check @Subfield.subtype
#check @Subfield.subtype_injective
#check @Subring.toSubfield
#check @Ch7.def_7_2_5_subfield_iff
#check @Subfield.mem_toSubring
#check @Ch7.def_7_2_5_extension_subtype_injective
