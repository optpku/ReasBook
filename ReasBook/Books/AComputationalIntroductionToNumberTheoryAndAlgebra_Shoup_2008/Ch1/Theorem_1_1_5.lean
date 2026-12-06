/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Lemmas
public import Mathlib.Data.Int.ModEq

/-!
# Division with remainder for `ℤ`
-/

public section

/-
Theorem 1.1.5 (division with remainder property). For `a, b : ℤ` with `b > 0`, there exist unique
`q, r : ℤ` such that `a = b * q + r` and `0 ≤ r < b`. (The source carries its own numbering,
"Theorem 1.4", for this same statement.)

Mathlib owns this fact exactly, under the `Int` namespace. The canonical statement
`Int.ediv_emod_unique''` bundles existence *and* uniqueness: for `b ≠ 0`,

`a / b = q ∧ a % b = r ↔ r + b * q = a ∧ 0 ≤ r ∧ r < |b|`.

Under the source hypothesis `0 < b` we have `b ≠ 0` and `|b| = b`, so the right-hand side is
precisely `a = b * q + r ∧ 0 ≤ r < b`, and the `↔` yields both existence (instantiate with the
canonical quotient `a / b` and remainder `a % b`) and uniqueness of the pair `(q, r)`. The
companions `Int.emod_nonneg` and `Int.emod_lt_of_pos` supply the two bounds, and
`Int.emod_add_mul_ediv` supplies the reassembly `a % b + b * (a / b) = a`; `Int.existsUnique_equiv`
and `Int.existsUnique_equiv_nat` are the existence-and-uniqueness forms phrased via congruence.

Per the decision ladder this item only identifies an existing canonical notion, so the source-facing
entry is the labeled `#check` block below and no new declaration is introduced.
-/
#check @Int.ediv_emod_unique''
#check @Int.existsUnique_equiv
#check @Int.existsUnique_equiv_nat
#check @Int.emod_nonneg
#check @Int.emod_lt_of_pos
#check @Int.emod_add_mul_ediv

end
