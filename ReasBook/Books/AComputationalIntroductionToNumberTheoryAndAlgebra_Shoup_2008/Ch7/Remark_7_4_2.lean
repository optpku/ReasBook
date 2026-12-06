/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_4_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_4_7

/-!
# Remark 7.4.2: root bounds and interpolation beyond the reals and complexes

Remark 7.4.2 is motivational rather than a separate theorem. Over the real or complex numbers,
every polynomial of degree `k` has at most `k` distinct roots, and every set of `k` points admits a
unique interpolating polynomial of degree less than `k`. The subsequent results extend these
facts to much more general, though not completely arbitrary, coefficient rings.

The precise generalizations are formalized in the following items. The integral-domain root
bound is `Ch7.theorem_7_4_6_card_le_natDegree` (with degree and set-cardinality forms
`Ch7.theorem_7_4_6_card_le_degree` and `Ch7.theorem_7_4_6_ncard_isRoot_le`), while unique
degree-bounded interpolation is `Ch7.lagrangeInterpolateDegreeEval` together with
`Ch7.lagrangeInterpolateUnique`, under `Ch7.Assumption_7_4_2`. The checks below record that these
existing owners are available; no new declaration is introduced by this remark.
-/

namespace Ch7

/- Remark 7.4.2: canonical statements witnessing the familiar facts over a general coefficient
ring, owned by Theorems 7.4.6 and 7.4.7. -/
#check @Ch7.theorem_7_4_6_card_le_natDegree
#check @Ch7.theorem_7_4_6_card_le_degree
#check @Ch7.lagrangeInterpolateDegreeEval
#check @Ch7.lagrangeInterpolateUnique
#check @Polynomial.ncard_rootSet_le
#check @Lagrange.degree_interpolate_lt

end Ch7
