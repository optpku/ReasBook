/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Galois
public import Mathlib.RepresentationTheory.Rep.Basic

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

universe u

namespace FractionalIdeal

variable {G : Type u} [Group G]
variable (S : Type u) [CommRing S] [IsDomain S] [MulSemiringAction G S]
variable (L : Type u) [Field L] [Algebra S L] [IsFractionRing S L]

def idealRep : Rep ℤ G :=
  Rep.ofMulDistribMulAction G (FractionalIdeal S⁰ L)ˣ

end FractionalIdeal
