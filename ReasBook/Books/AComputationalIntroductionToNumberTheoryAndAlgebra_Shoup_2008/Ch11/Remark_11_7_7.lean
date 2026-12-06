/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Proposition_11_6_1_SharedKey
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_6_1

/-!
# Remark 11.7.7: provenance of the §11.3 key establishment protocol

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 359.




This item is a bibliographic and historical note: it asserts no mathematical theorem, defines no
object, and supplies no formal relation between the §11.3 protocol and the cited literature. The
citations `[34]`, `[74]`, `[18]`, the attribution of said paper as the origin of public key
cryptography, the attribution of Exercises 11.13 and 11.14, and the remark that the field is rich
are recorded here as prose and are not formalised as Lean data. What the remark points at already
has canonical owners in this repository, rechecked below:

* the `§11.3` protocol's mathematical content is the shared-key agreement
  `diffieHellman_sharedKey_agree` of Proposition 11.6.1;
* the computational problem it poses is `diffieHellmanProblem` of Definition 11.6.1 with the
  explicit answer value `DiffieHellmanProblem.present` and its correctness bridge;
* the decisional Diffie–Hellman assumption discussed after the §11.3 problem is decision on
  correct Diffie–Hellman answers, `IsDiffieHellmanAnswer`, whose decision form and characterisation
  are recorded by the computing side of Remark 11.6.11. No hardness conjecture, cost model, or
  security claim is asserted here, matching the source, which only refers the reader to a survey.
-/

@[expose] public section

namespace DiscreteLog

universe u

-- Remark 11.7.7 (§11.4 Notes): the §11.3 Diffie–Hellman key establishment protocol is the content
-- of the existing owners below; the remark itself introduces nothing new.
#check @diffieHellman_sharedKey_agree
#check @diffieHellmanProblem
#check @diffieHellmanProblem_ofPresentation
#check @DiffieHellmanProblem.present
#check @IsDiffieHellmanAnswer
#check @IsDiffieHellmanAnswer_iff
#check @isDiffieHellmanAnswer_present
#check @diffieHellmanProblem_solver

end DiscreteLog
