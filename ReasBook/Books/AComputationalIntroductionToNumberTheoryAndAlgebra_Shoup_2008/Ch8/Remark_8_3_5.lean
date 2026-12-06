/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_10

/-!
# Remark 8.3.5: a handy independence tool

The source reads: "The next theorem is quite handy in proving the independence of random
variables in a variety of algebraic settings." The remark asserts no proposition and introduces
no notion, construction, or data; it is a forward pointer to Theorem 8.13, whose statement and
proof obligations live in `Ch8/Theorem_8_3_10.lean`.
-/

-- Remark 8.3.5. The indicated theorem is Theorem 8.13, formalized in
-- `Ch8/Theorem_8_3_10.lean`: `#check` below records the uniform-law and the independence
-- clauses of that theorem, which later proofs of algebraic independence should cite directly.
#check ProbabilityTheory.theorem_8_3_10_uniform_add_shift
#check ProbabilityTheory.theorem_8_3_10_indepFun_add_shift
#check ProbabilityTheory.theorem_8_3_10_jointLaw_add_shift
