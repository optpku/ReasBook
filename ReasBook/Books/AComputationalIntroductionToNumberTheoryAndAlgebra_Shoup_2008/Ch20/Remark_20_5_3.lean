/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_8_Splitting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_1_CRT
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_3_Splitting

/-!
Remark 20.5.3 (source: "We begin by discussing the basic mathematical ideas that will allow us to
efficiently split `f` into two non-trivial factors, and then we present a somewhat more elaborate
algorithm that completely factors `f`.").

This remark is expository and navigational: it introduces no definition, theorem, or algorithm body
of its own. It announces the plan of §20.4.2 "Equal degree factorization". The mathematical notions
it names are already owned by the canonical declarations of the surrounding items:

- the Chinese-remainder `F`-algebra isomorphism `θ : E ⟶ ∏ᵢ Eᵢ` of Proposition 20.5.1, the transport
  used to organize the equal-degree factorization, is `EdFComplexity.crtAlgEquiv`;
- the "partial factorization `f = ∏_{h ∈ H} h`" held at each stage is
  `EdFComplexity.PartialFactorization`;
- "split `f` into two non-trivial factors" is the stage relation
  `EdFComplexity.PartialFactorization.Refines`;
- "completely factors `f`" corresponds to the stopping condition `|H| = r`,
  `EdFComplexity.PartialFactorization.IsComplete`;
- the splitting polynomial `Mₖ` of (20.4) driving each split step is
  `EdFComplexity.splittingPoly`.

The labeled block below records these canonical owners against the remark.
-/

open Polynomial

public section

/-
Remark 20.5.3: the equal-degree factorization algorithm begins by splitting `f` into two
non-trivial factors and then iterates the same splitting strategy until the partial factorization is
complete. The canonical owners named by this navigational remark are:

* `EdFComplexity.crtAlgEquiv`, the Chinese-remainder `F`-algebra equivalence used to organize the
  splitting computation;
* `EdFComplexity.PartialFactorization`, a current stage `f = ∏_{h ∈ H} h`;
* `EdFComplexity.PartialFactorization.Refines`, one nontrivial split of a stage factor;
* `EdFComplexity.PartialFactorization.IsComplete`, the termination condition `|H| = r`;
* `EdFComplexity.splittingPoly`, the splitting polynomial `Mₖ = X ^ ((qᵏ - 1) / 2) - 1`.

The remark asserts no separate mathematical proposition, so its labeled entry is this canonical
`#check` block.
-/
#check EdFComplexity.crtAlgEquiv
#check EdFComplexity.PartialFactorization
#check EdFComplexity.PartialFactorization.Refines
#check EdFComplexity.PartialFactorization.IsComplete
#check EdFComplexity.splittingPoly
