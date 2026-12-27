/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

noncomputable section

universe u v

namespace NumberField

namespace InfinitePlace

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

noncomputable def placeAbove (p : InfinitePlace K) : InfinitePlace L :=
  Classical.choose (comap_surjective (k := K) (K := L) p)

end InfinitePlace

end NumberField
