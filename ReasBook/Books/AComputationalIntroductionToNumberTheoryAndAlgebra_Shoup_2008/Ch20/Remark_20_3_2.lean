/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_3_3

/-!
# Remark 20.3.2: alternative derivations of the square-free decomposition

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 545.


The remark is explanatory: it states no independent mathematical assertion. Its content is the
pointer from Algorithm SFD to its two formal dependencies, the basis theorem (recorded locally as
Theorem 20.3.1) and the output specification `ANTLocal.Ch20.IsSquarefreeDecomposition` (Definition 20.3.3). The canonical
entries are the theorem clauses `gcdDerivative_eq_self_eq_expand` and
`gcdDerivative_eq_self_eq_sfdPthRoot_pow` together with the decomposition API
`ANTLocal.Ch20.IsSquarefreeDecomposition`.
-/

public section

open Polynomial

namespace EdFComplexity

/-
Remark 20.3.2 (basis): Theorem 20.3.1 (1), the theorem on which Algorithm SFD is based:
for monic `f` of positive degree with `gcd(f, D(f)) = f`, one has `f = expand F p g`.
-/
#check @gcdDerivative_eq_self_eq_expand

/-
Remark 20.3.2 (basis): Theorem 20.3.1 (2), its perfect-field `p`th-root form
`sfdPthRoot p f ^ p = f`.
-/
#check @gcdDerivative_eq_self_eq_sfdPthRoot_pow

/-
Remark 20.3.2 (output specification): Definition 20.3.3, the square-free decomposition predicate
`ANTLocal.Ch20.IsSquarefreeDecomposition f L` that the algorithm's output must satisfy.
-/
#check @ANTLocal.Ch20.IsSquarefreeDecomposition

end EdFComplexity
