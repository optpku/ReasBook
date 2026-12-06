/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin

/-!
# Generating random primes with the Miller–Rabin test (source §10.3, Remark 10.2.1)

This module records the opening remark of §10.3: the Miller–Rabin test is the most practical
known primality test, and is therefore widely used, especially in cryptographic applications
that need to generate large random primes (as seen in §4.7). The section goes on to discuss
how the test is used in several practically relevant scenarios for generating large primes.

The remark owns no mathematical object of its own. Its subject is the Miller–Rabin test set
`L′ₙ` and the procedure `MR` formalized in `Ch10.Algorithm_10_3_1_MillerRabin`; the surviving
mathematical content of the test (its §9.7 classification as a Monte Carlo algorithm for the
language of composite numbers) is not given a formal owner here.
-/

public section

open Ch10

/-
Remark 10.2.1

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 329.





The remark is expository and asserts no proposition; it forwards to the §10.3 scenarios. Its
mathematical subject is the existing Miller–Rabin owner, anchored below.
-/

#check Ch10.millerRabinSet_subset_nonzero

end
