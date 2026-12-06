/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure

/-!
# Remark 21.4.1: attribution of Algorithm AKS

Shoup, §21.3 (Notes): "The algorithm presented here is due to Agrawal, Kayal, and
Saxena [6]."

Reference [6]: M. Agrawal, N. Kayal, and N. Saxena, *PRIMES is in P*, Annals of
Mathematics 160(2):781–793, 2004.

This remark is a bibliographic attribution of history and authorship; it asserts no
mathematical proposition about the algorithm. The deterministic primality-testing procedure it
refers to is the existing project owner `AKS.aks : ℕ → Bool` (Shoup §21.2, Fig. 21.1), stated
in `Ch21.Theorem_21_3_4_AksProcedure`. Because the item identifies an existing canonical notion
rather than introducing new mathematics, the labeled entry below is a `#check` recording that
owner; downstream statements should cite `AKS.aks` directly.
-/

public section

/-
Remark 21.4.1: the deterministic primality-testing procedure of Chapter 21 is
`AKS.aks : ℕ → Bool`. This is a labeling check for the existing project owner; the
bibliographic remark itself asserts nothing about the algorithm.
-/
#check (AKS.aks : ℕ → Bool)
