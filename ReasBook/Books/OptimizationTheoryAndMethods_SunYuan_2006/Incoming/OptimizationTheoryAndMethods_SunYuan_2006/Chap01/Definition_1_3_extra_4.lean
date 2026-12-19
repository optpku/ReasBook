/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.TangentNormalCone
public import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat

/- The tangent-cone characterizations and inner normal cone are in `Set`. -/

#check @_root_.Set.innerNormalConeAt
#check @_root_.Set.posTangentConeAt_eq_polar_innerNormalConeAt
#check @_root_.Set.mem_posTangentConeAt_iff_exists_seq_nonneg_smul_sub
