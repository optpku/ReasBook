/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_8_Index
public import NumberFields_Keune_2023.Ch9.Proposition_9_7_Ramification
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-! # Proposition 9.8 · Keune, *Number Fields* -/

@[expose] public section

universe u v

namespace NumberFieldText.Ch9
open NFComplex NFUnique NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000 in
lemma transfer_complex (r : ℕ) (hr : 0 < r) (K : Type*) [Field K] [NumberField K]
    (E : Type*) [Field E] [NumberField E] [IsTotallyComplex E] [IsAbelianGalois ℚ E]
    (e : K ≃ₐ[ℚ] E) (hd : Module.finrank ℚ E = 2 ^ r) (hu : Away E 2) :
    IsTotallyComplex K ∧ IsAbelianGalois ℚ K ∧ Module.finrank ℚ K = 2^r ∧ OnlyTwoRamifiesIn K := by
  have ht : IsTotallyComplex K := by
    letI := e.symm.toAlgHom.toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra E K
  have hk := e.toLinearEquiv.finrank_eq.trans hd
  have h := away_hom K E e.toAlgHom 2 hu
  have hn : Module.finrank ℚ K ≠ 1 := hk.trans_ne (ne_of_gt (one_lt_pow₀ (by decide) hr.ne'))
  obtain ⟨q,hq,hbad⟩ := NumberField.exists_not_isUnramifiedIn (K := K) (𝒪 := 𝓞 K) hn
  have he : q = 2 := Classical.byContradiction fun hne => hbad (h q hq hne)
  subst q
  exact ⟨ht, IsAbelianGalois.of_algHom e.toAlgHom,hk,h,(ramifies_iff_not_isUnramifiedIn 2 K).mpr hbad⟩

set_option maxHeartbeats 2000000 in
/-- The complex abelian degree-2^r fields ramified only at 2 are the
cyclotomic field at level 2^(r+1) and the indicated sine subfield at the
next level. -/
theorem totallyComplex_abelian_onlyTwoRamifies_iff (r : ℕ) (hr : 0 < r)
    [NeZero (2 ^ (r + 1))] [NeZero (2 ^ (r + 2))]
    (K : Type u) [Field K] [NumberField K] :
    let M := CyclotomicField (2 ^ (r + 2)) ℚ
    (NumberField.IsTotallyComplex K ∧ IsAbelianGalois ℚ K ∧
      Module.finrank ℚ K = 2 ^ r ∧ NumberField.OnlyTwoRamifiesIn K) ↔
      Nonempty (K ≃ₐ[ℚ] CyclotomicField (2 ^ (r + 1)) ℚ) ∨
      ∃ ζ : M, IsPrimitiveRoot ζ (2 ^ (r + 2)) ∧
        Nonempty (K ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({ζ - ζ⁻¹} : Set M)) := by
  intro M
  letI : IsCyclotomicExtension {2^(r+2)} ℚ M := CyclotomicField.isCyclotomicExtension _ _
  letI : IsAbelianGalois ℚ M := IsCyclotomicExtension.isAbelianGalois {2^(r+2)} ℚ M
  constructor
  · rintro ⟨ht,ha,hd,hu⟩
    obtain ⟨f⟩ := embed_cyclo r hr K hd hu.1
    let A : IntermediateField ℚ M := f.fieldRange
    let e : K ≃ₐ[ℚ] A := f.equivFieldRange
    letI : IsTotallyComplex A := by
      letI := e.toAlgHom.toRingHom.toAlgebra
      exact isTotallyComplex_of_algebra K A
    let z := IsCyclotomicExtension.zeta (2^(r+2)) ℚ M
    have hz : IsPrimitiveRoot z (2^(r+2)) := IsCyclotomicExtension.zeta_spec _ _ _
    rcases classify M r hr A (e.toLinearEquiv.finrank_eq.symm.trans hd) z hz with ⟨g⟩|he
    · exact Or.inl ⟨e.trans g.some⟩
    · exact Or.inr ⟨z,hz,⟨e.trans (IntermediateField.equivOfEq he)⟩⟩
  · rintro (⟨e⟩|⟨z,hz,⟨e⟩⟩)
    · let E := CyclotomicField (2^(r+1)) ℚ
      letI : IsCyclotomicExtension {2^(r+1)} ℚ E := CyclotomicField.isCyclotomicExtension _ _
      letI : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {2^(r+1)} ℚ E
      letI : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S := {2^(r+1)})
        ⟨_,Set.mem_singleton _,by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < r+1 by omega)⟩
      exact transfer_complex r hr K E e.some (cyclo_deg r E) (cyclo_away r E)
    · let F := IntermediateField.adjoin ℚ ({z-z⁻¹} : Set M)
      letI : IsAbelianGalois ℚ F := IsAbelianGalois.tower_bot ℚ F M
      letI : IsTotallyComplex F := sine_complex M r z hz
      exact transfer_complex r hr K F e (sine_deg M r hr z hz) (away_hom F M F.val 2 (cyclo_away (r+1) M))

end NumberFieldText.Ch9
