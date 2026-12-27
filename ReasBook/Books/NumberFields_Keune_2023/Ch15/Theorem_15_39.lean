/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Deep
public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import NumberFields_Keune_2023.Ch14.Definition_14_61
public import NumberFields_Keune_2023.Ch13.Definition_13_54
public import NumberFields_Keune_2023.Ch15.Notation_15_8
public import NumberFields_Keune_2023.Ch15.Remark_15_35_SIdealClassGroup
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_NTorsionCharacters
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_NthRootSUnits

/-! # Theorem 15.26 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

def HasPrimeDivisorsIn (𝔪 : Modulus K) (S : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  (∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ 𝔪.finitePart ↔ p ∈ S) ∧
    𝔪.infinitePart = Set.univ

theorem hasPrimeDivisorsIn_iff (𝔪 : Modulus K) (S : Set (HeightOneSpectrum (𝓞 K))) :
    𝔪.HasPrimeDivisorsIn S ↔
      (∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ 𝔪.finitePart ↔ p ∈ S) ∧
        𝔪.infinitePart = Set.univ := Iff.rfl

theorem HasPrimeDivisorsIn.finiteExponent_pos {𝔪 : Modulus K}
    {S : Set (HeightOneSpectrum (𝓞 K))} (h : 𝔪.HasPrimeDivisorsIn S)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ S) : 0 < 𝔪.finiteExponent p :=
  (finiteExponent_pos_iff_dvd 𝔪 p).mpr ((h.1 p).mpr hp)

end Modulus

open Modulus NFExist
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1900000 in
theorem isClassFieldFor_nthRootSUnits (n : ℕ) (hn : 0 < n)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hζ : (primitiveRoots n K).Nonempty)
    (hdiv : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hCl : Subsingleton (SIdealClassGroup K S))
    (E : Type u) [Field E] [NumberField E] [Algebra K E]
    (hE : IsNthRootSUnitsExtension n S E) :
    ∃ r : ℕ, ∀ m : Modulus K, m.HasPrimeDivisorsIn S →
      (∀ p ∈ S, r ≤ m.finiteExponent p) →
      IsClassFieldFor K (m.conductorSubgroup ⊓ Subgroup.nthTorsion n) E :=
  by
  letI : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  obtain ⟨r,hr⟩ := NFExist.deep_class hn hζ hS hdiv
    (NFExist.outside_principal hS.toFinset (by rw [hS.coe_toFinset];exact hCl)) hE
  exact ⟨r,fun m hm ht => hr m hm.2 hm.1 ht⟩

set_option maxHeartbeats 1900000 in
theorem isClassField_nthRootSUnits (n : ℕ) (hn : 0 < n)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hζ : (primitiveRoots n K).Nonempty)
    (hdiv : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hCl : Subsingleton (SIdealClassGroup K S))
    (E : Type u) [Field E] [NumberField E] [Algebra K E]
    (hE : IsNthRootSUnitsExtension n S E) :
    ∃ r : ℕ, ∀ 𝔪 : Modulus K, 𝔪.HasPrimeDivisorsIn S →
      (∀ p ∈ S, r ≤ 𝔪.finiteExponent p) →
      IsClassField K (Modulus.DirichletChar K 𝔪) (𝔪.nthTorsionCharacters n) E := by
  obtain ⟨r,hr⟩ := isClassFieldFor_nthRootSUnits n hn S hS hζ hdiv hCl E hE
  refine ⟨r,?_⟩
  intro m hm ht
  obtain ⟨hf,d,g,he⟩ := hr m hm ht
  obtain ⟨e⟩ := level_equiv m n
  refine ⟨Finite.of_injective e e.injective,d,g,globalRayCharacters E,inferInstance,
    Modulus K × Modulus E,inferInstance,inferInstance,levelSystem (toGlobal m) E,?_⟩
  ext χ
  change toGlobal m χ ∈ DirichletCharKernel K E ↔ _
  rw [he]
  exact toGlobal_mem m n χ

set_option maxHeartbeats 1900000 in
theorem hasClassField_nthTorsionCharacters (n : ℕ) (hn : 0 < n)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hζ : (primitiveRoots n K).Nonempty)
    (hdiv : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hCl : Subsingleton (SIdealClassGroup K S)) :
    ∃ r : ℕ, ∀ 𝔪 : Modulus K, 𝔪.HasPrimeDivisorsIn S →
      (∀ p ∈ S, r ≤ 𝔪.finiteExponent p) →
      HasClassField K (Modulus.DirichletChar K 𝔪) (𝔪.nthTorsionCharacters n) := by
  let E := nthRootSUnitsAdjoin n S
  letI : FiniteDimensional K E := finite_model hn hζ hS
  letI : NumberField E := NumberField.of_module_finite K E
  obtain ⟨r,hr⟩ := isClassField_nthRootSUnits n hn S hS hζ hdiv hCl E
    (isNthRootSUnitsExtension_nthRootSUnitsAdjoin n hn S)
  refine ⟨r,?_⟩
  intro m hm ht
  obtain ⟨_,d,g,H,iH,ι,o,i,C,hC⟩ := hr m hm ht
  exact ⟨E,inferInstance,inferInstance,inferInstance,d,g,H,iH,ι,o,i,C,hC⟩

end NumberField
