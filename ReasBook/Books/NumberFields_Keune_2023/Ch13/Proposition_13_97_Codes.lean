/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Finite
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_DirichletLSeries

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

open _root_.Ideal

abbrev Code := ((𝓞 K) ⧸ M.finitePart) × (InfinitePlace K → Prop)

def code (a : 𝓞 K) : Code M := (Ideal.Quotient.mk M.finitePart a, signs a)

def allowed : Set (Code M) :=
  {c | ∃ (a : 𝓞 K) (x : Kˣ), (x:K) = a ∧ toPrincipalIdeal (𝓞 K) K x ∈ M.raySubgroup ∧ code M a = c}

lemma allowed_finite : (allowed M).Finite := by
  letI : Finite ((𝓞 K) ⧸ M.finitePart) := Ring.HasFiniteQuotients.finiteQuotient M.finitePart_ne_bot
  exact Set.toFinite _

lemma ray_coprime : M.raySubgroup ≤ M.coprimeSubgroup := by
  rintro _ ⟨a,ha,rfl⟩
  exact oneModSubgroup_le_primeToSubgroup M ha

lemma code_iff {a : 𝓞 K} {x : Kˣ} (hx : (x : K) = a) :
    code M a ∈ allowed M ↔ toPrincipalIdeal (𝓞 K) K x ∈ M.raySubgroup := by
  constructor
  · rintro ⟨b,y,hy,hr,h⟩
    have hxy := congruent M hx hy (ray_coprime M hr)
      (congrArg Prod.fst h.symm) (congrArg Prod.snd h.symm)
    have hdiv : toPrincipalIdeal (𝓞 K) K x / toPrincipalIdeal (𝓞 K) K y ∈ M.raySubgroup :=
      ⟨x/y,hxy,map_div _ _ _⟩
    simpa using M.raySubgroup.mul_mem hdiv hr
  · exact fun h => ⟨a,x,hx,h,rfl⟩

set_option maxHeartbeats 1300000 in
lemma class_iff (J I : (Ideal (𝓞 K))⁰) (hj : FractionalIdeal.mk0 K J ∈ M.coprimeSubgroup)
    (C : M.RayClassGroup) (he : idealClass M J hj = C⁻¹) :
    (∃ h,idealClass M I h = C) ↔ FractionalIdeal.mk0 K (J * I) ∈ M.raySubgroup := by
  rw [map_mul]
  have h (hi : FractionalIdeal.mk0 K I ∈ M.coprimeSubgroup) :
      idealClass M I hi = C ↔ FractionalIdeal.mk0 K J * FractionalIdeal.mk0 K I ∈ M.raySubgroup := by
    rw [← mul_inv_eq_one, mul_comm,← he]
    unfold idealClass
    rw [← map_mul]
    exact QuotientGroup.eq_one_iff _
  constructor
  · rintro ⟨hi,hi'⟩
    exact (h hi).mp hi'
  · intro hr
    have hi : FractionalIdeal.mk0 K I ∈ M.coprimeSubgroup := by
      simpa using M.coprimeSubgroup.mul_mem (M.coprimeSubgroup.inv_mem hj) (ray_coprime M hr)
    exact ⟨hi,(h hi).mpr hr⟩

end NumberField.Modulus.NFRay
