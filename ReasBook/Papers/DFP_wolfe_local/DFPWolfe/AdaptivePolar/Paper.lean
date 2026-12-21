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
* Lemma 4, `concreteEntryContinuation`, bounds all entries of both polar matrices
  uniformly along the adaptive orbit. The even corrections start at cycle one,
  the odd estimates at cycle zero, and the reciprocal power has rates 1/2 and 3/2.
* Theorem 7, `Example.concreteCounterexample`, treats the explicit planar parameters.
* Corollary 8, `identityInitialization`, gives the example with initial inverse Hessian `I`.

`uniformMatrixStep` and `Reference.spectralErrors` use the spectral norm.
`Example.concreteGeometry` and `Example.concreteRealization` specialize the
orbit and interpolation estimates to the parameters of Section 2.

For Section 5, `FiniteExperiment.feedback` and `FiniteExperiment.radius_step`
give the finite adaptive recursion. The ratio tests in `adaptiveStrongWolfe`
and the coefficient bound in `finiteCertificate` are hypotheses on the data.
-/
