/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.IsField

/-!
# Remark 7.2.2: the two integral-domain facts that follow

Shoup, §7.1.2 Zero divisors and integral domains (source lines 10432-10434): "The next two theorems
state some facts which pertain specifically to integral domains."

This remark is an unnumbered transitional signpost: it asserts no proposition, defines no object,
and introduces no hypothesis. It only announces the two results that follow it, Theorem 7.5 (the
characteristic of an integral domain is zero or prime) and Theorem 7.6 (every finite integral
domain is a field). No source-facing predicate is introduced here; the remark merely names the
shared vocabulary those theorems are stated over, all of which is already owned by canonical mathlib
declarations:

* `IsDomain R`, the data-free class for an integral domain (the ambient object of both theorems);
* `CharP R n` and `CharZero R`, the characteristic owners appearing in Theorem 7.5;
* `Finite R` and `IsField R`, the finiteness hypothesis and the conclusion of Theorem 7.6.

The theorems themselves, and their characteristic/finiteness statements, are formalized by their own
items; the check-only block below records the vocabulary the remark points at.
-/

/- Remark 7.2.2: the canonical mathlib owners referenced by the two announced integral-domain
theorems. Shoup, §7.1.2 (source lines 10432-10434): "The next two theorems state some facts which
pertain specifically to integral domains." This remark carries no mathematical assertion, so the
labeled entry is this check-only block rather than a new declaration. -/
#check @IsDomain
#check @CharP
#check @CharZero
#check @Finite
#check @IsField
