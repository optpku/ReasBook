/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_50_Fixed
public import NumberFields_Keune_2023.Ch15.Theorem_15_50_Fibers
public import NumberFields_Keune_2023.Ch15.Theorem_15_49

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFChebotarev
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Ideal MulAction Modulus.NFDensity
variable [FiniteDimensional K L] [IsGalois K L]
variable (E : IntermediateField K L) (τ : Gal(L/E))

def good : Set (Ideal (𝓞 E)) :=
  {r | (r ∈ frobSet τ ∧ Ideal.absNorm r = Ideal.absNorm (r.under (𝓞 K))) ∧
    Algebra.IsUnramifiedIn (𝓞 L) (r.under (𝓞 K))}

lemma under_max {r : Ideal (𝓞 E)} [r.IsMaximal] :
    (r.under (𝓞 K)).IsMaximal :=
  (Ideal.comap_isPrime _ r).isMaximal (Ideal.IsIntegral.comap_ne_bot _ (NeZero.ne r))

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma good_density [IsAbelianGalois E L] :
    HasDirichletDensity E (good E τ) (1 / (finrank E L : ℝ)) := by
  have hd : HasDirichletDensity E (frobSet τ) (1 / (finrank E L : ℝ)) := by
    rw [frobSet_eq]
    exact hasDirichletDensity_frobenius_eq E L τ
  obtain ⟨m,hm⟩ := NFReciprocity.ramified_level K L
  refine away (m.induce E) (keep_norm hd (fun _ h => h.1) K)
    (fun _ h => h.1.1) (fun _ h => h.1.1.1) ?_
  intro r hr hn
  refine ⟨fun h => ⟨h,?_⟩, fun h => h.1⟩
  letI hmax := under_max E (r := r)
  by_contra h
  apply hn
  rw [Ideal.dvd_iff_le, Modulus.induce_finitePart, Ideal.map_le_iff_le_comap]
  exact Ideal.dvd_iff_le.mp (hm ⟨r.under (𝓞 K),hmax.isPrime,NeZero.ne _⟩ h)

lemma change_frob {r : Ideal (𝓞 E)} [r.IsMaximal] {q : Ideal (𝓞 L)}
    [q.LiesOver r] (h : Ideal.absNorm r = Ideal.absNorm (r.under (𝓞 K))) :
    IsArithFrobAt (𝓞 E) τ q ↔ IsArithFrobAt (𝓞 K) (τ.restrictScalars K) q := by
  letI : q.LiesOver (r.under (𝓞 K)) := Ideal.LiesOver.trans q r _
  rw [congruence r q,congruence (r.under (𝓞 K)) q,h]
  rfl

lemma below (r : good E τ) : r.val.under (𝓞 K) ∈ frobSet (τ.restrictScalars K) := by
  obtain ⟨⟨⟨hr,_,q,hq,hqr,ht⟩,hn⟩,hu⟩ := r.property
  exact ⟨under_max E,hu,q,hq,Ideal.LiesOver.trans q r.val _,(change_frob E τ hn).mp ht⟩

def project (r : good E τ) : frobSet (τ.restrictScalars K) :=
  ⟨r.val.under (𝓞 K),below E τ r⟩

end NumberField.NFChebotarev
