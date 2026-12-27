/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_48_Density
public import NumberFields_Keune_2023.Ch13.Definition_13_53
public import NumberFields_Keune_2023.Ch13.Lemma_13_24_Modulus
public import Mathlib.Data.Finset.Lattice.Fold
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_DirichletLSeries
public import NumberFields_Keune_2023.Ch13.Proposition_13_99_PrimeValue
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity

/-! # Theorem 15.33 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

namespace NumberField

universe u
open Modulus Modulus.NFDensity
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2200000 in
/-- The primes with the same values as a given ideal for every character in
a finite subgroup have Dirichlet density the reciprocal of its order.
Each prime value uses the primitive level and is zero off that level. -/
theorem hasDirichletDensity_equal_character_values {K : Type u} [Field K] [NumberField K]
    (m : Modulus K) (X : Subgroup (Modulus.DirichletChar K m)) [Fintype X]
    (a : (Finset.univ.sup (fun χ : X ↦ Modulus.conductor χ.val)).coprimeSubgroup) :
    HasDirichletDensity K
      {p : Ideal (𝓞 K) | p.IsMaximal ∧
        ∃ P : (Ideal (𝓞 K))⁰, P.val = p ∧
          ∀ χ : X, ∃ A : (Modulus.conductor χ.val).coprimeSubgroup, A.val = a.val ∧
            Modulus.dirichletCharCoeff (Modulus.conductor χ.val)
              (Modulus.primitiveCharacter χ.val) P =
              (Modulus.DirichletChar.valueAt (Modulus.primitiveCharacter χ.val) A : ℂ)}
      (1 / (Nat.card X : ℝ)) := by
  classical
  let f := Finset.univ.sup (fun χ : X ↦ conductor χ.val)
  have hd : f ≤ m := Finset.sup_le fun χ _ =>
    (Modulus.le_iff_dvd _ _).mpr (conductor_dvd χ.val)
  obtain ⟨C,hC⟩ := RayClassGroup.transition_surjective hd (RayClassGroup.mk f a)
  have hl (χ : X) : conductor χ.val ≤ f :=
    Finset.le_sup (f := fun ψ : X => conductor ψ.val) (Finset.mem_univ χ)
  let A (χ : X) : (conductor χ.val).coprimeSubgroup :=
    ⟨a.val,Modulus.coprimeSubgroup_le ((Modulus.le_iff_dvd _ _).mp (hl χ)) a.property⟩
  have he (χ : X) : χ.val C = DirichletChar.valueAt (primitiveCharacter χ.val) (A χ) := by
    have ht := DFunLike.congr_fun (RayClassGroup.transition_comp (hl χ) hd) C
    change RayClassGroup.transition (hl χ) (RayClassGroup.transition hd C) =
      RayClassGroup.transition ((hl χ).trans hd) C at ht
    rw [hC,RayClassGroup.transition_mk] at ht
    refine (DFunLike.congr_fun ((induces_iff_comp_transition _ _ _).mp
      (primitiveCharacter_induces χ.val)) C).trans ?_
    exact congrArg (primitiveCharacter χ.val) ht.symm
  refine away m (shifted_density m X C) (fun _ h => h.1) (fun _ h => h.1) ?_
  intro p hp hn
  let P : (Ideal (𝓞 K))⁰ := ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr (NeZero.ne p)⟩
  have hc : FractionalIdeal.mk0 K P ∈ m.coprimeSubgroup := outside m p hp hn
  have hc' (χ : X) : dirichletCharCoeff (conductor χ.val)
      (primitiveCharacter χ.val) P = (χ.val (idealClass m P hc) : ℂ) := by
    unfold dirichletCharCoeff
    rw [dif_pos (Modulus.coprimeSubgroup_le (conductor_dvd χ.val) hc)]
    exact congrArg (fun x : ℂˣ => (x : ℂ))
      (primitiveCharacter_induces χ.val ⟨_,hc⟩).symm
  constructor
  · intro h
    obtain ⟨_,hχ⟩ := (shifted_iff m X C P hp).mp h
    refine ⟨hp,P,rfl,fun χ => ⟨A χ,rfl,?_⟩⟩
    rw [hc',hχ χ,he χ]
  · rintro ⟨_,Q,hQ,h⟩
    obtain rfl : Q = P := Subtype.ext hQ
    apply (shifted_iff m X C P hp).mpr
    refine ⟨hc,fun χ => ?_⟩
    obtain ⟨B,hB,hχ⟩ := h χ
    rw [hc',show B = A χ from Subtype.ext hB] at hχ
    rw [he χ]
    exact _root_.Units.ext hχ

end NumberField
