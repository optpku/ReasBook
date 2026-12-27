/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

noncomputable section

universe u

namespace LocalField

variable (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsAbelianGalois F E]

structure ArtinMap where
  toFun : Fˣ →* Gal(E/F)
  ker_eq : toFun.ker = Algebra.normGroup F E
  isSurjective : Function.Surjective toFun

namespace ArtinMap

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsAbelianGalois F E]

def ofFun (ϑ : Fˣ →* Gal(E/F)) (h : ϑ.ker = Algebra.normGroup F E)
    (hs : Function.Surjective ϑ) : ArtinMap F E :=
  ⟨ϑ, h, hs⟩

theorem toFun_ofFun (ϑ : Fˣ →* Gal(E/F)) (h : ϑ.ker = Algebra.normGroup F E)
    (hs : Function.Surjective ϑ) : (ofFun ϑ h hs).toFun = ϑ :=
  rfl

theorem norm_le_ker (ϑ : ArtinMap F E) : Algebra.normGroup F E ≤ ϑ.toFun.ker :=
  ϑ.ker_eq.ge

noncomputable def localReciprocityMap (ϑ : ArtinMap F E) :
    Fˣ ⧸ Algebra.normGroup F E →* Gal(E/F) :=
  QuotientGroup.lift (Algebra.normGroup F E) ϑ.toFun ϑ.norm_le_ker

theorem ker_eq_normGroup (ϑ : ArtinMap F E) : ϑ.toFun.ker = Algebra.normGroup F E :=
  ϑ.ker_eq

theorem surjective (ϑ : ArtinMap F E) : Function.Surjective ϑ.toFun :=
  ϑ.isSurjective

end ArtinMap

end LocalField
