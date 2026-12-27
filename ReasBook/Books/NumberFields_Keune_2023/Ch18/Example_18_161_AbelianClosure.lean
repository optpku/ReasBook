/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

noncomputable section

universe u v

namespace IntermediateField

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]

def abelianClosure : IntermediateField K L :=
  sSup {E : IntermediateField K L | IsAbelianGalois K E}

end IntermediateField

end
