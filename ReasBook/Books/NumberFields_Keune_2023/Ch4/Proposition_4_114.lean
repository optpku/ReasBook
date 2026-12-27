/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_114_ClassMap
public import NumberFields_Keune_2023.Ch4.Proposition_4_114_Orbits
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

universe u

namespace RealQuadratic

variable {K : Type u} [Field K] [NumberField K]

theorem classOfOrbit_bijective (m : ℕ) (hm : 1 < m) (hsf : Squarefree m)
    {β : 𝓞 K} (hβ : (β : K) ^ 2 = (m : K))
    (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    Function.Bijective (classOfOrbit m β hβ) := by
  refine ⟨classOfOrbit_injective m hm hsf β hβ hgen,?_⟩
  intro c
  obtain ⟨t,ht⟩ := classOfTriple_surjective m hm hsf β hβ hgen c
  exact ⟨orbitOf m t,ht⟩

theorem nonempty_classGroup_equiv_gammaOrbit (m : ℕ) (hm : 1 < m) (hsf : Squarefree m)
    {β : 𝓞 K} (hβ : (β : K) ^ 2 = (m : K))
    (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    Nonempty (ClassGroup (𝓞 K) ≃ GammaOrbit m) :=
  ⟨(Equiv.ofBijective (classOfOrbit m β hβ) (classOfOrbit_bijective m hm hsf hβ hgen)).symm⟩

end RealQuadratic
