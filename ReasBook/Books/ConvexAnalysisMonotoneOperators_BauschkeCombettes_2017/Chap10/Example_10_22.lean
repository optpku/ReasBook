/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u v w

variable {𝕜 : Type u} {E : Type v} {β : Type w}

variable [Semiring 𝕜] [PartialOrder 𝕜]
variable [AddCommMonoid E] [LinearOrder E] [IsOrderedAddMonoid E] [Module 𝕜 E]
variable [PosSMulMono 𝕜 E] [PartialOrder β]

/-- Example 10.22: a monotone or antitone function on a linearly ordered module is quasiconvex on
the whole space. The textbook extended-real-valued statement on a real vector space is the
specialization `𝕜 = ℝ` and `β = EReal`. -/
-- Proof sketch: split into the increasing and decreasing cases; then apply
-- `Monotone.quasiconvexOn` or `Antitone.quasiconvexOn` on `Set.univ`.
theorem quasiconvexOn_univ_of_monotone_or_antitone
    {f : E → β} (hf : Monotone f ∨ Antitone f) :
    QuasiconvexOn 𝕜 Set.univ f :=
  hf.elim Monotone.quasiconvexOn Antitone.quasiconvexOn
