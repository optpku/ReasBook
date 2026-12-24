/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/- Corollary 30.5: this item is a direct recall of the canonical mean ergodic theorem for
contracting continuous linear maps on a real Hilbert space. -/
#check ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection

/- Companion recall: the textbook Cesàro average is the canonical owner `birkhoffAverage`. -/
#check birkhoffAverage

/- Companion recall: the fixed-point subspace in the owner theorem is the kernel of `T - 1`,
hence equivalently the kernel of `id - T`. -/
#check LinearMap.eqLocus_eq_ker_sub
