/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Rat.Defs

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace Rep.FiniteCyclicGroup

variable {R : Type u} {G : Type v} [CommRing R] [CommGroup G] [Fintype G] (A : Rep.{w, u, v} R G)
  (g : G)

noncomputable abbrev normHomCompSubUniform : ShortComplex (ModuleCat.{w} R) :=
  ShortComplex.mk (ModuleCat.ofHom A.norm.hom.toLinearMap)
    (ModuleCat.ofHom (applyAsHom A g - 𝟙 A).hom.toLinearMap)
    (by ext; simp [sub_hom, applyAsHom, norm])

noncomputable abbrev subCompNormHomUniform : ShortComplex (ModuleCat.{w} R) :=
  ShortComplex.mk (ModuleCat.ofHom (applyAsHom A g - 𝟙 A).hom.toLinearMap)
    (ModuleCat.ofHom A.norm.hom.toLinearMap)
    (by ext; simp [sub_hom, applyAsHom, norm])

noncomputable def herbrandQuotient (A : Rep R G) (g : G) : ℚ :=
  (Nat.card (subCompNormHomUniform A g).homology : ℚ) /
    (Nat.card (normHomCompSubUniform A g).homology : ℚ)

theorem herbrandQuotient_def :
    herbrandQuotient A g =
      (Nat.card (subCompNormHomUniform A g).homology : ℚ) /
        (Nat.card (normHomCompSubUniform A g).homology : ℚ) := rfl

instance instFiniteHomologyNormHomCompSub [Finite A.V] :
    Finite (normHomCompSubUniform A g).homology := by
  have aux (S : ShortComplex (ModuleCat.{w} R)) (h : Finite S.X₂) :
      Finite S.homology := by
    letI := h
    let e : S.homology ≃ (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) :=
      S.moduleCatHomologyIso.toLinearEquiv.toEquiv
    letI : Finite (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) :=
      Finite.of_surjective _ (Submodule.Quotient.mk_surjective (p := LinearMap.range S.moduleCatToCycles))
    exact Finite.of_injective e e.injective
  exact aux (normHomCompSubUniform A g) (inferInstanceAs (Finite A.V))

instance instFiniteHomologySubCompNormHom [Finite A.V] :
    Finite (subCompNormHomUniform A g).homology := by
  have aux (S : ShortComplex (ModuleCat.{w} R)) (h : Finite S.X₂) :
      Finite S.homology := by
    letI := h
    let e : S.homology ≃ (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) :=
      S.moduleCatHomologyIso.toLinearEquiv.toEquiv
    letI : Finite (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) :=
      Finite.of_surjective _ (Submodule.Quotient.mk_surjective (p := LinearMap.range S.moduleCatToCycles))
    exact Finite.of_injective e e.injective
  exact aux (subCompNormHomUniform A g) (inferInstanceAs (Finite A.V))

end Rep.FiniteCyclicGroup
