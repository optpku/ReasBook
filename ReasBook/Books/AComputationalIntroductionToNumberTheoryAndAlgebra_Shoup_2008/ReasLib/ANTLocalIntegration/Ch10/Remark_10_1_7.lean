/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_7_Fermat

/-!
# Remark 10.1.7 (source §10.2): `L′ₙ ⊆ Lₙ`

Source (Shoup, §10.2):

> The Miller-Rabin test uses this set `L′ₙ`, in place of the set `Lₙ` defined above. It is clear
> from the definition that `L′ₙ ⊆ Lₙ`.

The set `L′ₙ` is the existing owner `Ch10.millerRabinSet` and `Lₙ` is `Ch10.fermatSet`; the
remark's mathematical content is the inclusion `millerRabinSet n ⊆ fermatSet n`, recorded here as
the labeled entry. The clause "uses `L′ₙ` in place of `Lₙ`" is the membership test of the existing
algorithm owner `Ch10.millerRabin`, which tests `millerRabinSet n`; it is not re-owned here.
-/

public section

namespace Ch10

/-- Remark 10.1.7 (Shoup §10.2): the Miller–Rabin set `L′ₙ` is contained in the Fermat set `Lₙ`.
Since `millerRabinSet n` begins with the very predicates `a ≠ 0` and `a ^ (n - 1) = 1` that
define `fermatSet n`, the inclusion holds for every `n : ℕ`. -/
theorem millerRabinSet_subset_fermatSet (n : ℕ) :
    millerRabinSet n ⊆ fermatSet n :=
  sorry

end Ch10
