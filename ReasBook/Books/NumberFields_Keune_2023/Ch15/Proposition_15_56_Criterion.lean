/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Calibrate
public import Mathlib.FieldTheory.KummerExtension

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFHasse NFExist NFChange NFSKummer NFPowersGlobal _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L] {n : ℕ}

/-- A condition formulated exclusively with ray symbols away from a finite set. -/
def vanishing (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (n : ℕ) (R : Set (HeightOneSpectrum (𝓞 K))) (V : Set (InfinitePlace K)) : Prop :=
  ∃ d : Modulus K, ∀ s : Finset (HeightOneSpectrum (𝓞 K)),
    (∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ d.finitePart → p ∈ s) →
    ∀ m : Modulus K, m.infinitePart = Set.univ →
      ∀ b ∈ side s n m Rᶜ Vᶜ, full K L (divisor s b) = 1

set_option maxHeartbeats 1800000 in
lemma embed_root (s : Finset (HeightOneSpectrum (𝓞 K)))
    (a : Kˣ) (ha : a ∈ Set.unit (s : Set (HeightOneSpectrum (𝓞 K))) K)
    (x : L) (hx : x ^ n = algebraMap K L (a : K))
    (hgen : IntermediateField.adjoin K ({x} : Set L) = ⊤) :
    Nonempty (L →ₐ[K] (nthRootSUnitsAdjoin n (s : Set (HeightOneSpectrum (𝓞 K))))) := by
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let U := nthRootSUnitsAdjoin n (s : Set (HeightOneSpectrum (𝓞 K)))
  have hx' : f x ∈ U := by
    apply mem_nthRootSUnitsAdjoin_of_pow_eq n _ (a := ⟨a,ha⟩)
    rw [← map_pow,hx,f.commutes]
  have he : (⊤ : IntermediateField K L) ≤ U.comap f := by
    rw [← hgen,IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
    exact hx'
  exact ⟨f.codRestrict U.toSubalgebra (fun y => he (show y ∈ (⊤ : IntermediateField K L) from trivial))⟩

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma selected (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty)
    (a : Kˣ) (x : L) (hx : x ^ n = algebraMap K L (a : K))
    (hgen : IntermediateField.adjoin K ({x} : Set L) = ⊤)
    (R : Set (HeightOneSpectrum (𝓞 K))) (V : Set (InfinitePlace K))
    (hv : vanishing L n R V) (t : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (s : Finset (HeightOneSpectrum (𝓞 K))) (m : Modulus K),
      t ⊆ s ∧ m.infinitePart = Set.univ ∧ a ∈ side s n m R V := by
  have hn' : 0 < n := by omega
  obtain ⟨d,hd⟩ := hv
  obtain ⟨r,hr,_⟩ := ram_level K L
  obtain ⟨s₀,hdiv,hs₀,_⟩ := large_set hn' (d ⊔ r)
  obtain ⟨w,hw⟩ := clear_classes (MonoidHom.id (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  let j := (FractionalIdeal.countEquiv K (toPrincipalIdeal (𝓞 K) K a)).toAdd.support
  let s := s₀ ∪ w ∪ (t ∪ j)
  have hs : s₀ ⊆ s := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hs' (p : HeightOneSpectrum (𝓞 K)) (hp : p.asIdeal ∣ d.finitePart) : p ∈ s :=
    hs (hs₀ p (hp.trans (show d ≤ d ⊔ r from le_sup_left).1))
  have hs'' (p : HeightOneSpectrum (𝓞 K)) (hp : p ∉ s) : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := by
    by_contra h
    exact hp (hs (hs₀ p (((finiteExponent_pos_iff_dvd r p).mp ((hr.1 p).mpr h)).trans
      (show r ≤ d ⊔ r from le_sup_right).1)))
  have hp : ∀ I, ∃ b, outside s I = divisor s b :=
    hw s (fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have ha : a ∈ Set.unit (s : Set (HeightOneSpectrum (𝓞 K))) K := by
    rw [sunit_eq,MonoidHom.mem_ker]
    exact (discarded _ s).mpr (fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _ h))
  let S := (s : Set (HeightOneSpectrum (𝓞 K)))
  let U := nthRootSUnitsAdjoin n S
  letI : FiniteDimensional K U := finite_model hn' hζ s.finite_toSet
  letI : NumberField U := NumberField.of_module_finite K U
  have hU := isNthRootSUnitsExtension_nthRootSUnitsAdjoin n hn' S
  letI : IsAbelianGalois K U := (radical_data hn' hζ hU).1
  obtain ⟨e⟩ := embed_root s a ha x hx hgen
  letI : Algebra L U := e.toRingHom.toAlgebra
  letI : IsScalarTower K L U := IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := U)
    (fun z => (e.commutes z).symm)
  have hdiv' (p : HeightOneSpectrum (𝓞 K)) (h : (n : 𝓞 K) ∈ p.asIdeal) : p ∈ s := hs (hdiv p h)
  obtain ⟨m,hm,hmatch⟩ := calibrate s hn hζ hdiv' hp hU d hs'
  refine ⟨s,m,fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ h),hm,hmatch R V ?_⟩
  apply (mem_kummerPowSubgroup_iff_pow_mem_range _ n a).mpr
  let H := (side s n m Rᶜ Vᶜ).map ((full K U).comp (divisor s))
  have hex : algebraMap L U x ∈ fixedField H := by
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨b,hb,rfl⟩
    let σ := full K U (divisor s b)
    have hh : σ.restrictNormal L = 1 :=
      (restrict_divisor s hs'' (no_ram hζ hU hdiv') b).trans (hd s hs' m hm b hb)
    change σ (algebraMap L U x) = _
    rw [← AlgEquiv.restrictNormal_commutes σ L x,hh,AlgEquiv.one_apply]
  refine ⟨⟨_,hex⟩,Subtype.ext ?_⟩
  change (algebraMap L U x)^n = algebraMap K U (a : K)
  rw [← map_pow,hx,← IsScalarTower.algebraMap_apply]

end NumberField.NFSplit
