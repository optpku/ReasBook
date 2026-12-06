/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_9_4

/-!
The same uniformly sampled hash key can be reused across independent inputs.
The following theorem controls the joint distance from uniform by a bound linear
in the number of applications.
-/

#check AntStatements.Ch8.repeated_leftover_hash_bound
