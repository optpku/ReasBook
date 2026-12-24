/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Lemma 2.30: an inner product space equipped with its weak topology is a Hausdorff space.

This is the standard `T2Space (WeakSpace 𝕜 E)` instance specialized to inner product spaces. -/
theorem innerProductSpace_weakSpace_t2Space : T2Space (WeakSpace 𝕜 E) :=
  inferInstance
