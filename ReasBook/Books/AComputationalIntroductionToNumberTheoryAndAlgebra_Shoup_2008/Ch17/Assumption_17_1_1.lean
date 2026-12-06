/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Logic.Nontrivial.Defs

/-!
# Assumption 17.1.1 (source §17.1): the coefficient ring is non-trivial

Shoup, §17.1 "Basic arithmetic", opens the chapter's general development by fixing the coefficient
ring:

> Throughout this section, `R` denotes a non-trivial ring.

This is the section's ambient setup: `R` is a ring, and `R` is not the degenerate one-element ring,
so that its zero and one differ. In mathlib the standing hypothesis is the pair `Ring R` and
`Nontrivial R`; because §17.1 uses the non-degeneracy only through the separation of `0` and `1`
(units, leading-coefficient conditions, and the `len`-based cost claims), the source's "non-trivial
ring" is faithfully the ring reading of `Nontrivial`, namely `(0 : R) ≠ 1`.

This item carries no carrier, operation, or algorithm of its own: it only records the ambient
hypothesis. The single labeled entry below is the section's characterization of "non-trivial ring",
stated as the canonical equivalence between mathlib's `Nontrivial R` (a type with two
distinct elements) and the ring-theoretic reading `(0 : R) ≠ 1` used throughout §17.1. The
degenerate case is mathlib's `Subsingleton R`, reached through `subsingleton_iff_zero_eq_one`.
Statements only; no declaration is introduced here.
-/

/-
Assumption 17.1.1

Throughout §17.1, `R` denotes a non-trivial ring: a ring that is not the degenerate one-element
ring. Mathlib's canonical owner is the typeclass `Nontrivial R`, whose ring reading over `Ring R`
is the separation `(0 : R) ≠ 1`; the degenerate side is `Subsingleton R`.
-/
#check @Nontrivial
#check @subsingleton_iff_zero_eq_one
#check @not_subsingleton_iff_nontrivial
#check @zero_ne_one
