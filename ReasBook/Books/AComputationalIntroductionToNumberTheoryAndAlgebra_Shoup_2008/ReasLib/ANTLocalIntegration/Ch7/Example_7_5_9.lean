/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_7_Addition
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Example 7.5.9: a finite field with non-prime cardinality

Follows Shoup's Example 7.40: the field `E := ZMod 2[X]/(X ^ 2 + X + 1)` has `4 = 2 ^ 2`
elements, so it is a finite field whose cardinality is not prime. No new carrier is introduced;
the statements use the type `Ch7.Example_7_5_7.E` together with its `Fintype` and `Field`
instances `Ch7.Example_7_5_7.instFintype` and `Ch7.Example_7_5_7.instField` (the latter is the
canonical `Field E` owner, recoverable by instance search).
-/

open Polynomial

public section

namespace Ch7

namespace Example_7_5_9

/-- **Example 7.5.9** (1): `E := ZMod 2[X]/(X ^ 2 + X + 1)` is a finite field seen as a
`ZMod 2`-vector space, and its cardinality is `2 ^ Module.finrank (ZMod 2) E`: a finite-dimensional
vector space over the finite field `ZMod 2` has cardinality the field size to the power of its
dimension. -/
theorem example_7_5_9_card :
    Fintype.card Ch7.Example_7_5_7.E
      = 2 ^ Module.finrank (ZMod 2) Ch7.Example_7_5_7.E :=
  sorry

/-- **Example 7.5.9** (2): the field `E := ZMod 2[X]/(X ^ 2 + X + 1)` has exactly `2 ^ 2 = 4`
elements. -/
theorem example_7_5_9_card_four : Fintype.card Ch7.Example_7_5_7.E = 4 :=
  sorry

/-- **Example 7.5.9** (3): this is the first example in the text of a finite field whose
cardinality is not prime: the field `E := ZMod 2[X]/(X ^ 2 + X + 1)` has cardinality `2 ^ 2 = 4`. -/
theorem example_7_5_9_not_prime : ¬ Nat.Prime (Fintype.card Ch7.Example_7_5_7.E) :=
  sorry

end Example_7_5_9

end Ch7

end

-- Canonical owners and reused instances visible on this item's surface. `E` is a field via the
-- reusable instance `Ch7.Example_7_5_7.instField`, used by the statements above.
#check @Ch7.Example_7_5_7.E
#check @Ch7.Example_7_5_7.instFintype
#check @Ch7.Example_7_5_7.instField
#check (inferInstance : Field Ch7.Example_7_5_7.E)
