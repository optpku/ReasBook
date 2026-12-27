/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace Rep.FiniteCyclicGroup

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

noncomputable def H0G (A : Rep R G) (g : G) : ModuleCat R :=
  ShortComplex.moduleCatLeftHomologyData (normHomCompSub A g) |>.H

noncomputable def H1G (A : Rep R G) (g : G) : ModuleCat R :=
  ShortComplex.moduleCatLeftHomologyData (subCompNormHom A g) |>.H

noncomputable def H0G_iso_homology (A : Rep R G) (g : G) :
    H0G A g ≅ (normHomCompSub A g).homology :=
  (ShortComplex.moduleCatHomologyIso (normHomCompSub A g)).symm

noncomputable def H1G_iso_homology (A : Rep R G) (g : G) :
    H1G A g ≅ (subCompNormHom A g).homology :=
  (ShortComplex.moduleCatHomologyIso (subCompNormHom A g)).symm

end Rep.FiniteCyclicGroup
