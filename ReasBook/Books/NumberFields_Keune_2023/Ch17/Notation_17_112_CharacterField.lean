/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

noncomputable section

universe u

namespace IntermediateField

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

def fixedByCharacter (χ : Gal(E/F) →* ℂˣ) : IntermediateField F E :=
  fixedField χ.ker

def characterKernel (χ : Gal(E/F) →* ℂˣ) : Subgroup Gal(E/F) :=
  χ.ker

end IntermediateField
