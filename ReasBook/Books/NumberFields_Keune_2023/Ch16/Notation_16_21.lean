/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Lemma_11_41_PrincipalUnits
public import Mathlib.RingTheory.Norm.Defs

@[expose] public section

noncomputable section

universe u v

namespace Algebra

variable (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]

def normGroup : Subgroup Fˣ := (Units.map (Algebra.norm F : E →* F)).range

instance normGroup_normal : (normGroup F E).Normal := by
  unfold normGroup
  infer_instance

abbrev normGroupQuotient : Type u := Fˣ ⧸ normGroup F E

end Algebra

namespace ValuationSubring

variable {F : Type u} [Field F]

def conductorSet (A : ValuationSubring F) (E : Type v) [Field E] [Algebra F E] : Set ℕ :=
  {s : ℕ | A.higherPrincipalUnitGroup s ≤ Algebra.normGroup F E}

def conductorLevel (A : ValuationSubring F) (E : Type v) [Field E] [Algebra F E] : ℕ :=
  sInf (conductorSet A E)

def conductor (A : ValuationSubring F) (E : Type v) [Field E] [Algebra F E] : Ideal A :=
  IsLocalRing.maximalIdeal A ^ conductorLevel A E

variable {A : ValuationSubring F} {E : Type v} [Field E] [Algebra F E]

end ValuationSubring
