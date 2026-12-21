/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.Support.GeneralPolar.Theorem_1_StrongWolfeCounterexample
public import DFPWolfe.Support.GeneralPolar.Corollary_2_IdentityInitialization
public import DFPWolfe.Support.GeneralPolar.Theorem_3_PlanarConvergence
public import DFPWolfe.Support.GeneralPolar.Lemma_4_PolarContinuation
public import DFPWolfe.Support.GeneralPolar.Lemma_5_PolarGeometry
public import DFPWolfe.Support.GeneralPolar.Lemma_6_PolarInterpolation
public import DFPWolfe.Support.GeneralPolar.Lemma_7_PlanarSecantDegeneration
public import DFPWolfe.Support.GeneralPolar.Sequences
public import DFPWolfe.Support.GeneralPolar.Lemma_PolarDirectionUpdate
public import DFPWolfe.Support.GeneralPolar.Lemma_PolarEndpointWolfe
public import DFPWolfe.Support.GeneralPolar.Proposition_PolarRealization
public import DFPWolfe.Support.GeneralPolar.Lemma_PolarLimitingCycle
public import DFPWolfe.Support.GeneralPolar.Lemma_PolarParameterChoice
public import DFPWolfe.Support.GeneralPolar.Lemma_PolarCycleEstimates

/-!
# DFP counterexample — the general polar construction

This entry follows the general polar construction: Theorem 10, Corollary 11,
Lemma 12 and Theorem 13; the preliminary results are Lemmas 1–9, together with the unnumbered comparisons on the
same actual Wolfe orbit. Both Wolfe parameters
and the Hessian Hölder exponent
range over their full admissible intervals. The quantitative identity
normalization and all-dimensional extension retain the prescribed source data.

The earlier center-manifold and fixed-exponent polar constructions remain
available through `DFPWolfe.Support.Classical.Paper` and `DFPWolfe.Support.PolarOrbit.Paper`; the preserved
`DFPWolfe.Support.GeneralPolar.Proposition_8_CenterManifold` module is historical and is not
part of this manuscript entry. The current manuscript has thirteen theorem-like results under its shared counter. See `DFPWolfe/Support/GeneralPolar/README.md` for the exact correspondence.
-/
