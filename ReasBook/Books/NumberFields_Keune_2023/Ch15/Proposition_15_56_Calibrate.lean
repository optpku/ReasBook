/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Orthogonal

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFHasse NFExist NFChange NFSKummer NFPowersGlobal _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]
  (s : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ}

set_option maxHeartbeats 1800000 in
/-- The two orthogonality inclusions are exact by the S-unit and ray indices. -/
lemma calibrate (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hdiv : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ s)
    (hpr : ∀ I, ∃ a, outside s I = divisor s a)
    (hL : IsNthRootSUnitsExtension n (s : Set (HeightOneSpectrum (𝓞 K))) L)
    (d : Modulus K) (hs : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ d.finitePart → p ∈ s) :
    ∃ m : Modulus K, m.infinitePart = Set.univ ∧ ∀ R V,
      kummerPowSubgroup (K := K)
        (fixedField ((side s n m Rᶜ Vᶜ).map ((full K L).comp (divisor s)))) n ≤ side s n m R V := by
  let S := (s : Set (HeightOneSpectrum (𝓞 K)))
  have hS : S.Finite := s.finite_toSet
  have he : hS.toFinset = s := by ext;exact hS.mem_toFinset
  have hn' : 0 < n := by omega
  obtain ⟨_,hpow,_⟩ := radical_data hn' hζ hL
  obtain ⟨b,hb⟩ := artin_depth hS (no_ram hζ hL hdiv)
  obtain ⟨c,hc⟩ := natCard_nthPowerOneModQuotient hn' hζ S hS hdiv
  obtain ⟨r,hr,hdeep⟩ := deep s n hn' hζ
  obtain ⟨m,_,hi,hf,ht⟩ := deep_level s d hs (max b (max c r))
  have ht' (p) (hp : p ∈ s) : r ≤ m.finiteExponent p :=
    (le_max_right c r).trans ((le_max_right _ _).trans (ht p hp))
  obtain ⟨hdiag,hk⟩ := NFPowersGlobal.finite_map (S := s) (m := m) (n := n)
    (fun p hp => hr.trans (ht' p hp)) hf (fun p hp => hdeep p hp _ (ht' p hp))
  have hcard := hc m hi hf (fun p hp =>
    (le_max_left c r).trans ((le_max_right _ _).trans (ht p hp)))
  have hart := hb m hi hf (fun p hp => (le_max_left _ _).trans (ht p hp))
  have hsep := separate hn' hζ hS hdiv (by rw [he];exact hpr) hL m hi (by rw [he];exact hk)
  let T := nthPowerOneMod n m
  let W := Set.unit S K
  let f := (full K L).comp (divisor s)
  have hu := NFExist.unit_index hn' hζ hS m hcard hsep
  have hindex : T.relIndex W = n ^ (S.ncard + Fintype.card (InfinitePlace K)) := by
    have hh := Subgroup.relIndex_mul_index (show T ≤ T ⊔ W from le_sup_left)
    change T.index = _ at hcard
    change (T ⊔ W).index = _ at hu
    rw [two_mul,pow_add] at hcard
    rw [Subgroup.relIndex_sup_left,hu,hcard] at hh
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hn' _) hh
  have hsur : Function.Surjective f := by
    intro σ
    obtain ⟨I,hI⟩ := NFReciprocity.full_surj m hart.1.1 σ
    obtain ⟨a,ha⟩ := hpr I.val
    rw [outside_fixed s I.val (fun p hp => I.property p
        ((finiteExponent_pos_iff_dvd m p).mpr ((hf p).mpr hp)))] at ha
    exact ⟨a,by rw [show f a = full K L (divisor s a) from rfl,← ha,hI]⟩
  have hw : W ≤ f.ker := by
    intro a ha
    change a ∈ Set.unit (s : Set (HeightOneSpectrum (𝓞 K))) K at ha
    rw [sunit_eq,MonoidHom.mem_ker] at ha
    rw [MonoidHom.mem_ker,show f a = full K L (divisor s a) from rfl,ha,map_one]
  refine ⟨m,hi,?_⟩
  intro R V
  have heq := side_inf s n m R V hn hζ hk
  refine matching hn' hζ hpow _ _ W f hsur hw (side_sup s n m R V hdiag hk)
    ?_ ?_ ?_ (orthogonal s m R V hn hζ hdiv hL hpow hi) ?_
  · rw [heq,hindex]
    rw [two_mul,pow_add] at hcard
    exact hcard
  · rw [heq,hindex]
    exact pow_pos hn' _
  · rw [heq]
    rintro _ ⟨a,rfl⟩
    exact (show Modulus.nthPowerSubgroup n ≤ T from le_sup_left) ⟨a,Subgroup.mem_top _,rfl⟩
  · have hh := orthogonal s m Rᶜ Vᶜ hn hζ hdiv hL hpow hi
    rw [show Rᶜᶜ = R from Set.ext fun _ => not_not,show Vᶜᶜ = V from Set.ext fun _ => not_not] at hh
    exact hh

end NumberField.NFSplit
