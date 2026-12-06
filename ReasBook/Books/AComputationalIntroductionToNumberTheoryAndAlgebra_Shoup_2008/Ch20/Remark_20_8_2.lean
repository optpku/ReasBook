/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_2_1

/-!
# Remark 20.8.2: attribution of the minimal-polynomial algorithm

Source Remark 20.8.2 (chapter 20, §20.7 "Notes"). The item is a purely bibliographic note: it
identifies the author of the algorithm of §20.2 for computing minimal polynomials over finite
fields, and asserts no mathematical statement of its own. The algorithm itself is formalized by
the §20.2 items of this chapter; this file records the source passage and its reference.

Reference [43]: J. Gordon, "Very simple method to find the minimal polynomial of an arbitrary
non-zero element of a finite field", Electronic Letters 12:663–664, 1976.

This is bibliographic prose: authorship and historical provenance are not encoded as
mathematics. The algorithmic referent of §20.2 is the existing minimal-polynomial API
`MinimalPolynomialQuotient.minpoly_aeval_eq_mk` of `Ch20.Proposition_20_2_1`, checked below.
-/

public section

-- Remark 20.8.2: The algorithm in §20.2 for computing minimal polynomials over finite fields is
-- due to Gordon [43]. The remark asserts no mathematical proposition; the check records the
-- existing §20.2 owner it refers to.
#check MinimalPolynomialQuotient.minpoly_aeval_eq_mk
