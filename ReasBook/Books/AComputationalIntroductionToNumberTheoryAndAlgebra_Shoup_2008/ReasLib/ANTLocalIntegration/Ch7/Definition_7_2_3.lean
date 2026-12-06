/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Definition 7.2.3: subrings

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 191.




The canonical mathlib owner is the bundled `Subring R`. Its fields are exactly the three source
clauses: `Subring.toAddSubgroup` (with the canonical `AddGroup` instance on the carrier) is clause
(i), `Subring.mul_mem` is clause (ii), and `Subring.one_mem` is clause (iii). The source's
consequent ring structure on `S` is the canonical instance `Subring.toRing`, and its `0` and `1` are
`Subring.coe_zero`/`Subring.coe_one`. Mathlib has no separate "extension ring" owner: the extension
relation is the injective inclusion `Subring.subtype S : S →+* R`. The declarations and `#check`
block below re-expose these shipped owners in the source's own phrasing rather than introducing a
competing bundling of "subset plus operations".
-/

public section

universe u

namespace Ch7

/-- Definition 7.2.3 (1): a subset `S` of a ring `R` is a subring exactly when
`1_R ∈ S` and `S` is closed under addition, negation, and multiplication — the source's literal
expanded characterization. The left-hand side records the canonical bundled owner as the existence
of a `Subring R` with carrier `S`, and the right-hand side is the source's explicit `∈ S` closure
surface. -/
theorem isSubring_iff {R : Type u} [Ring R] (S : Set R) :
    (∃ T : Subring R, (T : Set R) = S) ↔
      (1 : R) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S ∧ -a ∈ S ∧ a * b ∈ S) :=
  sorry

/-- Definition 7.2.3 (2): a subring `S` of a ring `R` is an additive subgroup of `R`, the source's
first clause. Stated faithfully as an explicit subset condition — `0 ∈ S`, additively closed, and
closed under negation — via the canonical bundled owner `Subring` of `R`. -/
theorem subring_isAddSubgroup {R : Type u} [Ring R] (S : Subring R) :
    (0 : R) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ ∀ a ∈ S, -a ∈ S :=
  sorry

/-- Definition 7.2.3 (3): a subring `S` of a ring `R` is closed under multiplication, the source's
second clause. This is mathlib's canonical `Subring.mul_mem`. -/
theorem subring_mul_mem {R : Type u} [Ring R] (S : Subring R) {a b : R} (ha : a ∈ S)
    (hb : b ∈ S) : a * b ∈ S :=
  sorry

/-- Definition 7.2.3 (4): the multiplicative identity `1_R` belongs to a subring `S` of a ring
`R`, the source's third clause. This is mathlib's canonical `Subring.one_mem`. -/
theorem subring_one_mem {R : Type u} [Ring R] (S : Subring R) : (1 : R) ∈ S :=
  sorry

/-- Definition 7.2.3 (5): the operations of `R` make a subring `S` into a ring in its own right,
the source's consequent "a subring `S` of `R` is made into a ring" clause. This is the canonical
mathlib instance `Subring.toRing`, exposed as a named bridge on the carrier `S`. -/
@[reducible]
def subring_toRing (R : Type u) [Ring R] (S : Subring R) : Ring S :=
  inferInstanceAs (Ring S)

/-- Definition 7.2.3 (6): the additive identity of the ring `S` is `0_R` and its multiplicative
identity is `1_R`, the source's "`0_R` is the additive identity of `S` and `1_R` is the
multiplicative identity of `S`" clause, stated through mathlib's coercion lemmas. -/
theorem subring_zero_one_coe (R : Type u) [Ring R] (S : Subring R) :
    (0 : S) = (0 : R) ∧ (1 : S) = (1 : R) :=
  sorry

/-- Definition 7.2.3 (7): a ring `R` is an extension ring of its subring `S`, the source's "one
may also call `R` an extension ring of `S`" clause. Stated through the canonical injective
inclusion `Subring.subtype S : S →+* R` rather than a competing bundled owner. -/
theorem subring_subtype_injective (R : Type u) [Ring R] (S : Subring R) :
    Function.Injective (Subring.subtype S) :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Definition 7.2.3, plus the source-facing bridge declarations.
#check @Subring
#check @Subring.toAddSubgroup
#check @Subring.mem_toAddSubgroup
#check @Subring.mul_mem
#check @Subring.one_mem
#check @Subring.toRing
#check @Subring.subtype
#check @Ch7.isSubring_iff
#check @Ch7.subring_isAddSubgroup
#check @Ch7.subring_mul_mem
#check @Ch7.subring_one_mem
#check @Ch7.subring_toRing
#check @Ch7.subring_zero_one_coe
#check @Ch7.subring_subtype_injective
