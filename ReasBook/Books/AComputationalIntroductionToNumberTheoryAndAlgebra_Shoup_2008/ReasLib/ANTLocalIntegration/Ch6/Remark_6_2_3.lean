/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_2_4

/-!
# Remark 6.2.3: all subgroups of `ℤ` and `ℤ_n` are the `mℤ` and `dℤ_n`

Shoup, §6.2. The abelian groups `ℤ` and `ℤ_n` are important enough that one should completely
characterize their subgroups. The subgroups occurring in Examples 6.2.2 and 6.2.3 (the subgroups
`mℤ ⊆ ℤ` and `dℤ_n ⊆ ℤ_n`, mathlib's `AddSubgroup.zmultiples`) are then the only ones.

The remark asserts no new mathematical owner: its content is the completeness half of the two
following classifications, recorded as `Ch6.eq_zmultiples_of_nonneg` (Theorem 6.2.3) and
`Ch6.zmod_zmultiples_positive_divisor_unique` (Theorem 6.2.4). The two canonical statements are
checked below against arbitrary subgroups of `ℤ` and `ZMod n`.
-/

public section

namespace Ch6

/--
Remark 6.2.3 (1): every subgroup of `(ℤ, +)` is `mℤ` for a unique `m : ℕ`, so the subgroups of
the form `mℤ` exhaust all subgroups of `ℤ`.
-/
example (G : AddSubgroup ℤ) : ∃! m : ℕ, G = AddSubgroup.zmultiples (m : ℤ) :=
  eq_zmultiples_of_nonneg G

/--
Remark 6.2.3 (2): for `n > 0`, every subgroup of the additive group `ZMod n` is `dℤ_n` for a
unique positive `d` dividing `n`, so the subgroups of the form `dℤ_n` exhaust all subgroups of
`ℤ_n`.
-/
example (n : ℕ) (hn : 0 < n) (G : AddSubgroup (ZMod n)) :
    ∃! d : ℕ, 0 < d ∧ d ∣ n ∧ G = AddSubgroup.zmultiples (d : ZMod n) :=
  zmod_zmultiples_positive_divisor_unique n hn G

end Ch6

end
