/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Counterexample
public import DFPWolfe.AdaptivePolar.Convergence.Planar
public import DFPWolfe.AdaptivePolar.Polar.Entries
public import DFPWolfe.AdaptivePolar.Asymptotics.Orbit
public import DFPWolfe.AdaptivePolar.Finite.Prescription
public import DFPWolfe.AdaptivePolar.Finite.Interpolant

/-!
# On the nonconvergence of the DFP method

The results below are in the namespace `DFPWolfe.AdaptivePolar`.

* Theorem 1, `strongWolfeCounterexample`, gives the sharp counterexample for every
  dimension at least two, prescribed Wolfe coefficients and Hessian exponent in `(0,1)`.
* Theorem 2, `planarConvergenceOfStrongConvex`, gives planar convergence with a
  locally Lipschitz Hessian under the weak Wolfe conditions.
* Lemma 4, `concreteEntryContinuation`, gives asymptotic expansions for the
  entries of both polar matrices. The remainder bounds are uniform in the cycle
  index j. The leading even entry grows as 9/(4τⱼ²) as τⱼ tends to zero.
  The even expansion starts at j = 1, with the initial matrix given separately.
  The odd expansion and the bounds on τⱼ to the power −3/2 start at j = 0.
* Theorem 7, `Example.concreteCounterexample`, treats the explicit planar parameters.
* Corollary 8, `identityInitialization`, gives the example with initial inverse Hessian `I`.

`uniformMatrixStep` and `Reference.spectralErrors` use the spectral norm.
`Example.concreteGeometry` and `Example.concreteRealization` specialize the
orbit and interpolation estimates to the parameters of Section 2.

For Section 5, `FiniteExperiment.feedback` and `FiniteExperiment.radius_step`
give the finite adaptive recursion. The ratio tests in `adaptiveStrongWolfe`
and the coefficient bound in `finiteCertificate` are hypotheses on the data.
-/
