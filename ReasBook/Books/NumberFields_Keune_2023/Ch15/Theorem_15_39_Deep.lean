/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_13_Descent
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Separate
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_RayDual
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Model

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFSKummer NFChange NFPowersGlobal NFHasse

set_option maxHeartbeats 2000000 in
lemma artin_depth [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (hS : S.Finite)
    (hu : ∀ p : HeightOneSpectrum (𝓞 K), p ∉ S → Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    ∃ r : ℕ, ∀ m : Modulus K, m.infinitePart = Set.univ →
      (∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ m.finitePart ↔ p ∈ S) →
      (∀ p ∈ S, r ≤ m.finiteExponent p) → m.IsArtinMapFor L (full K L) := by
  obtain ⟨d,hd,ha⟩ := ram_level K L
  refine ⟨hS.toFinset.sup d.finiteExponent,?_⟩
  intro m hm hs ht
  apply full_artin
  · intro p hp
    exact (hs p).mpr (Classical.byContradiction (fun h => hp (hu p h)))
  · apply le_trans _ ha.1.2
    apply Subgroup.map_mono
    intro a h
    constructor
    · intro p hp
      have hpS : p ∈ S := Classical.byContradiction (fun h => (hd.1 p).mp hp (hu p h))
      have hle : d.finiteExponent p ≤ m.finiteExponent p :=
        (Finset.le_sup (f := d.finiteExponent) (hS.mem_toFinset.mpr hpS)).trans (ht p hpS)
      exact (h.1 p (hp.trans_le hle)).trans
        (WithZero.exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr hle)))
    · exact fun v _ hv => h.2 v (hm.symm ▸ Set.mem_univ v) hv

set_option maxHeartbeats 2000000 in
/-- The Kummer class field at every sufficiently deep level. The only
class-group input used is the explicit principal representation away
from the chosen set of primes. -/
lemma deep_class [Algebra K L] [FiniteDimensional K L]
    (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) (hS : S.Finite)
    (hdiv : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hpr : ∀ I, ∃ a, outside hS.toFinset I = divisor hS.toFinset a)
    (hL : IsNthRootSUnitsExtension n S L) :
    ∃ r : ℕ, ∀ m : Modulus K, m.infinitePart = Set.univ →
      (∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ m.finitePart ↔ p ∈ S) →
      (∀ p ∈ S, r ≤ m.finiteExponent p) →
      IsClassFieldFor K (m.conductorSubgroup ⊓ Subgroup.nthTorsion n) L := by
  obtain ⟨hab,hpow,_⟩ := radical_data hn hζ hL
  letI := hab
  obtain ⟨d,hd⟩ := artin_depth hS (no_ram hζ hL hdiv)
  obtain ⟨c,hc⟩ := natCard_nthPowerOneModQuotient hn hζ S hS hdiv
  obtain ⟨r,hr,hdeep⟩ := deep hS.toFinset n hn hζ
  refine ⟨max d (max c r),?_⟩
  intro m hm hs ht
  have ht' (p) (hp : p ∈ hS.toFinset) : r ≤ m.finiteExponent p :=
    (le_max_right c r).trans ((le_max_right _ _).trans (ht p (hS.mem_toFinset.mp hp)))
  obtain ⟨_,hk⟩ := finite_map (S := hS.toFinset) (m := m) (n := n)
    (fun p hp => hr.trans (ht' p hp))
    (fun p => (hs p).trans hS.mem_toFinset.symm)
    (fun p hp => hdeep p hp _ (ht' p hp))
  have hcard := hc m hm hs (fun p hp =>
    (le_max_left c r).trans ((le_max_right _ _).trans (ht p hp)))
  apply realize m (hd m hm hs (fun p hp => (le_max_left _ _).trans (ht p hp))) hpow
  obtain ⟨e⟩ := root_group hn hζ hL
  rw [Nat.card_congr e.toEquiv]
  change _ ≤ Nat.card (Set.unit S K ⧸ (powMonoidHom n : Set.unit S K →* Set.unit S K).range)
  rw [sUnitModNthPowers_card n hn S hS hζ]
  exact ray_bound_pow hn hζ hS hpr m (fun p =>
    (finiteExponent_pos_iff_dvd m p).trans (hs p)) hcard
    (separate hn hζ hS hdiv hpr hL m hm hk)

set_option maxHeartbeats 2000000 in
/-- Real conorm with the domain mapped by the level character embedding.
Index both ray levels so that they cover the entire target as well. -/
def levelSystem {H : Type u} [CommGroup H] (r : H →* globalRayCharacters K)
    (L : Type u) [Field L] [NumberField L] [Algebra K L] :
    ConormSystem K L H (globalRayCharacters L) (Modulus K × Modulus L) where
  levelK i := i.1
  levelL i := i.1.induce L ⊔ i.2
  levelHK i := (levelRayCharacters i.1).comap ((globalRayCharacters K).subtype.comp r)
  levelHL i := (levelRayCharacters (i.1.induce L ⊔ i.2)).comap (globalRayCharacters L).subtype
  levelHK_mono := fun _ _ h => Subgroup.comap_mono (NFDescent.level_mono h.1)
  levelHL_mono := fun _ _ h =>
    Subgroup.comap_mono (NFDescent.level_mono (sup_le_sup (NFCharacter.induce_le_of_le h.1) h.2))
  conorm := (conorm K L).comp r
  conorm_mem_levelHL := by
    rintro i x ⟨ψ,hψ⟩
    apply NFDescent.level_mono (show i.1.induce L ≤ i.1.induce L ⊔ i.2 from le_sup_left)
    exact ⟨_,(conorm_at_modulus (L := L) (r x) i.1 ψ hψ).symm⟩
  levelHK_top := by
    intro x _
    obtain ⟨m,h⟩ := (r x).property
    exact Subgroup.mem_iSup_of_mem (m,1) h
  levelHL_top := by
    intro y _
    obtain ⟨m,h⟩ := y.property
    exact Subgroup.mem_iSup_of_mem (1,m) (NFDescent.level_mono le_sup_right h)

end NumberField.NFExist
