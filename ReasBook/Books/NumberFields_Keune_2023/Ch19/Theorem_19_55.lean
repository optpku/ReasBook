/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Konig

/-! # Theorem 19.42 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

theorem nonempty_projectiveLimitCone_of_compact_t2 {I : Type u} [Preorder I] [IsDirectedOrder I]
    (X : Iᵒᵖ ⥤ TopCat.{max v u}) [∀ i, Nonempty (X.obj i)] [∀ i, CompactSpace (X.obj i)]
    [∀ i, T2Space (X.obj i)] : Nonempty (TopCat.limitCone X).pt := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system X

end
