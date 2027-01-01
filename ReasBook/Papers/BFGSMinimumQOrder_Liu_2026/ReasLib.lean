/-
Authors: Zichen Wang, Yin Liu
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib.lean
-/

import ReasLib.Analysis.Calculus.ContDiff.AffineBounds
import ReasLib.Analysis.Calculus.ContDiff.AffineCutoffBump
import ReasLib.Analysis.Calculus.ContDiff.AffineCutoffBump.CenterJet
import ReasLib.Analysis.Calculus.ContDiff.AffineCutoffBump.DisjointInterpolation
import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumBounds
import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumCenterInterpolation
import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumInterpolation
import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumJets
import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumObjectiveInterpolation
import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumPointwise
import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumSummable
import ReasLib.Analysis.Calculus.ContDiff.ProductRule
import ReasLib.Analysis.Calculus.ContDiff.SupportBounds
import ReasLib.Analysis.Calculus.ContDiff.ZeroExtension
import ReasLib.Analysis.Calculus.ContDiff.ZeroExtensionJets
import ReasLib.Analysis.Calculus.ContDiff.ZeroExtensionJets.Outside
import ReasLib.Analysis.Calculus.Gradient.CoordinateChange
import ReasLib.Analysis.Calculus.Gradient.Hessian
import ReasLib.Analysis.Calculus.Gradient.HessianNorm
import ReasLib.Analysis.Calculus.ShrinkingSupportFinsum
import ReasLib.Analysis.Calculus.SmoothCutoff
import ReasLib.Analysis.Convergence.LogModulus
import ReasLib.Analysis.Convergence.QOrder
import ReasLib.Analysis.Convex.Hessian
import ReasLib.Analysis.Convex.HessianPerturbation
import ReasLib.Analysis.Convex.HessianPerturbation.Bounds
import ReasLib.Analysis.Convex.HessianPerturbation.Interpolation
import ReasLib.Analysis.InnerProductSpace.Congruence
import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import ReasLib.Geometry.Euclidean.Plane.Rotation
import ReasLib.LinearAlgebra.Matrix.BlockIdentity
import ReasLib.LinearAlgebra.Matrix.IdentityMatrixNotation
import ReasLib.Optimization.BFGS.AnalyticLift
import ReasLib.Optimization.BFGS.BranchFixedPoint
import ReasLib.Optimization.BFGS.BranchTube
import ReasLib.Optimization.BFGS.Embedding
import ReasLib.Optimization.BFGS.Extensions
import ReasLib.Optimization.BFGS.Interpolation
import ReasLib.Optimization.BFGS.LevelChoice
import ReasLib.Optimization.BFGS.LevelRates
import ReasLib.Optimization.BFGS.Levels
import ReasLib.Optimization.BFGS.PairBounds
import ReasLib.Optimization.BFGS.Projection
import ReasLib.Optimization.BFGS.ProjectionRun
import ReasLib.Optimization.BFGS.Realization
import ReasLib.Optimization.BFGS.ScalarTest
import ReasLib.Optimization.BFGS.ScaledIdentities
import ReasLib.Optimization.BFGS.ScaledSystem
import ReasLib.Optimization.BFGS.Schedule
import ReasLib.Optimization.BFGS.SexticBranches
import ReasLib.Optimization.BFGS.Trajectory
import ReasLib.Optimization.BFGS.TwoDimensional
import ReasLib.Optimization.BFGS.UniformBranch
import ReasLib.Optimization.LineSearch
import ReasLib.Optimization.QuasiNewton
import ReasLib.Topology.MetricSpace.PairwiseSeparation
import ReasLib.Topology.MetricSpace.ShrinkingBalls

/-!
# BFGS supporting results

These modules supply the analysis, matrix operations and trajectory constructions used by the paper.
-/
