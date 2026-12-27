/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Outside

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFChange NFReciprocity NFHasse ArtinAtModulus

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma drop_split {G : Type*} [CommGroup G] (f : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* G)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ p ∈ s, f (HeightOneSpectrum.primeIdealUnit K p) = 1)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (hI : outside s I = 1) : f I = 1 := by
  let e := (FractionalIdeal.countEquiv K I).toAdd
  have hfac : I = ∏ᶠ p : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.primeIdealUnit K p ^ e p :=
    ((FractionalIdeal.countEquiv K).symm_apply_apply I).symm
  rw [hfac]
  apply finprod_induction (fun J => f J = 1) (map_one f) (fun a b ha hb => by
    rw [map_mul,ha,hb,one_mul])
  intro p
  by_cases hp : p ∈ s
  · rw [map_zpow,hs p hp,one_zpow]
  have he := congrArg (fun J => (FractionalIdeal.countEquiv K J).toAdd p) hI
  rw [FractionalIdeal.countEquiv_apply,outside_count,if_pos hp,map_one] at he
  have hz : e p = 0 := he
  rw [hz,zpow_zero,map_one]

variable [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
lemma ram_level (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ m : Modulus K, m.IsRamificationModulus L ∧ m.IsArtinMapFor L (full K L) :=
  NFReciprocity.abelian K L (by
    intro E _ _ _ _ _ _
    exact exact_support (K := K) (L := E) fun d h e => cyclic_level d h e)

set_option maxHeartbeats 2000000 in
lemma force_base (hS : S.Finite) (hpr : ∀ I, ∃ a, NFHasse.outside hS.toFinset I = NFHasse.divisor hS.toFinset a)
    (hu : ∀ p : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (hw : ∀ v : InfinitePlace K, v.IsUnramifiedIn L)
    (hs : ∀ p ∈ S, full K L (HeightOneSpectrum.primeIdealUnit K p) = 1)
    (x : L) : ∃ d : K, algebraMap K L d = x := by
  obtain ⟨m,hr,ha⟩ := ram_level K L
  have hk (a : Kˣ) : full K L (toPrincipalIdeal (𝓞 K) K a) = 1 := by
    apply ha.1.2
    exact ⟨a,⟨fun p hp => ((hr.1 p).mp hp (hu p)).elim,
      fun v hv _ => ((hr.2 v).mp hv (hw v)).elim⟩,rfl⟩
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro σ
  obtain ⟨I,rfl⟩ := ha.2.1 σ
  obtain ⟨a,he⟩ := hpr I
  have h := drop_split (full K L) hS.toFinset (fun p hp => hs p (hS.mem_toFinset.mp hp))
    (I / toPrincipalIdeal (𝓞 K) K a) (by rw [map_div,div_eq_one];exact he)
  rw [map_div,hk,div_one] at h
  rw [h]
  rfl

end NumberField.NFExist
