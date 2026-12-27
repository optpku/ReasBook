/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-! # Corollary 1.52 · Keune, *Number Fields* -/

@[expose] public section

universe u

open IntermediateField

open scoped IntermediateField

namespace IsCyclotomicExtension.Rat

variable {K : Type u} [Field K] [CharZero K]
variable {m : ℕ} {ζ : K}

omit [CharZero K] in
/-- Every cyclotomic integer is a linear expression in the root over any
coefficient ring containing the inverse-pair generator. -/
private theorem exists_coeffs_add_inv {A : Type*} [CommRing A]
    (g : A →ₐ[ℤ] K) (t : A) (ht : g t = ζ + ζ⁻¹) (hz : ζ ≠ 0)
    {x : K} (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) :
    ∃ a b : A, x = g a + g b * ζ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = ζ := hx
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨algebraMap ℤ A r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a+c, b+d, by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a*c-b*d, a*d+b*c+t*b*d, ?_⟩
    simp only [map_sub, map_mul, map_add, ht]
    field_simp
    ring

/-- Inversion on a primitive root acts as the identity on its inverse-pair
field, and the two roots are distinct for conductor greater than two. -/
private theorem exists_inversion_fixing_add_inv [IsCyclotomicExtension {m} ℚ K]
    (hζ : IsPrimitiveRoot ζ m) (hm : 2 < m) :
    ∃ σ : K ≃ₐ[ℚ] K, σ ζ = ζ⁻¹ ∧
      (∀ a : ℚ⟮ζ + ζ⁻¹⟯, σ (a : K) = a) ∧ ζ ≠ ζ⁻¹ := by
  classical
  letI : NeZero m := ⟨by omega⟩
  let F := ℚ⟮ζ+ζ⁻¹⟯
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := m) (by omega)
  have hmin := (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
    (hζ.inv.minpoly_eq_cyclotomic_of_irreducible hirr)
  let σ := (hζ.powerBasis ℚ).equivOfMinpoly (hζ.inv.powerBasis ℚ)
    (by simpa only [IsPrimitiveRoot.powerBasis_gen] using hmin)
  have hσ : σ ζ = ζ⁻¹ := by
    simpa only [IsPrimitiveRoot.powerBasis_gen] using
      (hζ.powerBasis ℚ).equivOfMinpoly_gen (hζ.inv.powerBasis ℚ) _
  have fixed : σ.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext
    rintro x ⟨rfl⟩
    change σ (ζ + ζ⁻¹) = ζ + ζ⁻¹
    rw [map_add, map_inv₀, hσ, inv_inv, add_comm]
  have hfix (a : F) : σ (a : K) = a := DFunLike.congr_fun fixed a
  have hdiff : ζ ≠ ζ⁻¹ := by
    intro he
    exact hζ.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) hm
      (by rw [pow_two, show ζ * ζ = ζ * ζ⁻¹ from congrArg (ζ * ·) he, mul_inv_cancel₀ hz])
  exact ⟨σ,hσ,hfix,hdiff⟩

theorem isIntegralClosure_adjoin_add_inv [IsCyclotomicExtension {m} ℚ K]
    (hζ : IsPrimitiveRoot ζ m) (hm : 2 < m) :
    IsIntegralClosure (Algebra.adjoin ℤ ({AdjoinSimple.gen ℚ (ζ + ζ⁻¹)} : Set ℚ⟮ζ + ζ⁻¹⟯)) ℤ
      ℚ⟮ζ + ζ⁻¹⟯ := by
  classical
  letI : NeZero m := ⟨by omega⟩
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  let F := ℚ⟮ζ + ζ⁻¹⟯
  let t : F := AdjoinSimple.gen ℚ (ζ + ζ⁻¹)
  let S := Algebra.adjoin ℤ ({t} : Set F)
  let g : S →ₐ[ℤ] K := (F.val.restrictScalars ℤ).comp S.val
  let tS : S := ⟨t, Algebra.subset_adjoin rfl⟩
  obtain ⟨σ,hσ,hfix,hdiff⟩ := exists_inversion_fixing_add_inv hζ hm
  have ht : IsIntegral ℤ t := by
    apply (isIntegral_algebraMap_iff (algebraMap F K).injective).mp
    exact (hζ.isIntegral (by omega : 0 < m)).add (hζ.inv.isIntegral (by omega : 0 < m))
  change IsIntegralClosure S ℤ F
  refine ⟨Subtype.coe_injective, fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · have hi := hx.map (F.val.restrictScalars ℤ)
    obtain ⟨y, hy⟩ := (isIntegralClosure_adjoin_singleton hζ).isIntegral_iff.mp hi
    obtain ⟨a,b,hab⟩ := exists_coeffs_add_inv g tS rfl hz y.property
    have hx' : (x : K) = g a + g b * ζ := hy.symm.trans hab
    have hconj := congrArg σ hx'
    rw [hfix, map_add, map_mul, show σ (g a) = g a from hfix (a : F),
      show σ (g b) = g b from hfix (b : F), hσ] at hconj
    have hzero : g b = 0 := by
      by_contra hn
      exact hdiff (mul_left_cancel₀ hn (add_left_cancel (hx'.symm.trans hconj)))
    refine ⟨a, Subtype.ext ?_⟩
    change g a = (x : K)
    simpa [hzero] using hx'.symm
  · rintro ⟨a, rfl⟩
    exact adjoin_le_integralClosure ht a.property

theorem map_integralClosure_eq_adjoin_add_inv [IsCyclotomicExtension {m} ℚ K]
    (hζ : IsPrimitiveRoot ζ m) (hm : 2 < m) :
    (integralClosure ℤ ℚ⟮ζ + ζ⁻¹⟯).map ((ℚ⟮ζ + ζ⁻¹⟯).val.restrictScalars ℤ) =
      Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set K)  := by
  let F := ℚ⟮ζ + ζ⁻¹⟯
  let t : F := AdjoinSimple.gen ℚ (ζ + ζ⁻¹)
  have hs := isIntegralClosure_adjoin_add_inv hζ hm
  have he : integralClosure ℤ F = Algebra.adjoin ℤ ({t} : Set F) := by
    ext x
    change IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ ({t} : Set F)
    rw [hs.isIntegral_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [he, AlgHom.map_adjoin_singleton]
  rfl

open Module NumberField
open scoped NumberField

/-- Integral relative basis of a cyclotomic field over its real inverse-pair field. -/
theorem exists_relativeIntegralBasis_add_inv {K : Type*} [Field K] [NumberField K]
    {m : ℕ} [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 2 < m) :
    ∃ b : Basis (Fin 2) (𝓞 ℚ⟮ζ + ζ⁻¹⟯) (𝓞 K), b 0 = 1 ∧ (b 1 : K) = ζ := by
  classical
  letI : NeZero m := ⟨by omega⟩
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  let F := ℚ⟮ζ + ζ⁻¹⟯
  let t : F := AdjoinSimple.gen ℚ (ζ + ζ⁻¹)
  let g : (𝓞 F) →ₐ[ℤ] K := (F.val.restrictScalars ℤ).comp (IsScalarTower.toAlgHom ℤ (𝓞 F) F)
  have ht : IsIntegral ℤ t := by
    apply (isIntegral_algebraMap_iff (algebraMap F K).injective).mp
    exact (hζ.isIntegral (by omega : 0 < m)).add (hζ.inv.isIntegral (by omega : 0 < m))
  let tS : 𝓞 F := ⟨t, ht⟩
  obtain ⟨σ,hσ,hfix,hdiff⟩ := exists_inversion_fixing_add_inv hζ hm
  let z : 𝓞 K := ⟨ζ, hζ.isIntegral (by omega)⟩
  let v : Fin 2 → 𝓞 K := ![1,z]
  have hinj : Function.Injective g := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hr (a : 𝓞 F) : σ (g a) = g a := hfix (a : F)
  have hv : LinearIndependent (𝓞 F) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h := congrArg ((↑) : 𝓞 K → K) hc
    change g (c 0) * 1 + g (c 1) * ζ = 0 at h
    rw [mul_one] at h
    have h' := congrArg σ h
    rw [map_add, map_mul, hr, hr, hσ, map_zero] at h'
    have hz1 : g (c 1) = 0 := by
      by_contra hn
      exact hdiff (mul_left_cancel₀ hn (add_left_cancel (h.trans h'.symm)))
    have hz0 : g (c 0) = 0 := by simpa [hz1] using h
    intro i
    fin_cases i
    · exact (map_eq_zero_iff g hinj).mp hz0
    · exact (map_eq_zero_iff g hinj).mp hz1
  have hspan : ⊤ ≤ Submodule.span (𝓞 F) (Set.range v) := by
    intro x _
    obtain ⟨y, hy⟩ := (isIntegralClosure_adjoin_singleton hζ).isIntegral_iff.mp (show IsIntegral ℤ (x : K) from x.property)
    obtain ⟨a,b,hab⟩ := exists_coeffs_add_inv g tS rfl hz y.property
    have hx : x = a • v 0 + b • v 1 := by
      apply Subtype.ext
      change (x : K) = g a * 1 + g b * ζ
      rw [mul_one]
      exact hy.symm.trans hab
    rw [hx]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
  let b := Basis.mk hv hspan
  exact ⟨b, Basis.mk_apply _ _ _, congrArg ((↑) : 𝓞 K → K) (Basis.mk_apply hv hspan 1)⟩

end IsCyclotomicExtension.Rat
