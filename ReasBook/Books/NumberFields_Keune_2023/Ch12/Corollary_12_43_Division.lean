/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Cyclic
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public noncomputable section
open scoped IsMulCommutative Pointwise nonZeroDivisors NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
universe u
namespace FractionalIdeal.NFSup
set_option backward.isDefEq.respectTransparency false

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L)]

variable [IsCyclic Gal(L/K)] (P : Set (HeightOneSpectrum (𝓞 K)))

set_option maxHeartbeats 1300000 in
lemma divide_exponents (n : ℕ) (t : idealGroupSupportedAbove L P) :
    ∃ y : idealGroupSupportedAbove L P, ∀ q : HeightOneSpectrum (𝓞 L),
      count L q y.val.val = count L q t.val.val / (n : ℤ) := by
  let c := (countEquiv L t.val).toAdd
  let d := c.mapRange (fun a => a / (n : ℤ)) (by simp)
  let z := (countEquiv L).symm (Multiplicative.ofAdd d)
  have hz (q) : count L q z.val = count L q t.val.val / (n:ℤ) := by
    rw [← countEquiv_apply]
    simp only [z,MulEquiv.apply_symm_apply,toAdd_ofAdd,d,Finsupp.mapRange_apply]
    rfl
  have hs : z ∈ idealGroupSupportedAbove L P := by
    intro q hq; rw [hz,t.property q hq,Int.zero_ediv]
  exact ⟨⟨z,hs⟩,hz⟩

set_option maxHeartbeats 1300000 in
lemma solve (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)
    (x : idealGroupSupportedAbove L P) (hx : ∏ g : Gal(L/K),g • x = 1) :
    ∃ y : idealGroupSupportedAbove L P, σ • y / y = x := by
  let n := Fintype.card Gal(L/K)
  have hn : (n:ℤ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  obtain ⟨t,ht⟩ := delta_pow (X := ↥(idealGroupSupportedAbove L P)) σ hσ x hx
  obtain ⟨y,hy⟩ := divide_exponents P n t
  refine ⟨y,div_eq_iff_eq_mul.mpr ?_⟩
  apply Subtype.ext
  apply count_ext
  intro q
  obtain ⟨w,rfl⟩ := MulAction.surjective σ q
  change count L (σ • w) (σ • y.val).val = count L (σ • w) (x.val * y.val).val
  have hh := act_count σ w t.val
  change count L (σ • w) (σ • t).val.val = _ at hh
  rw [ht,Subgroup.coe_mul,Subgroup.coe_pow,Units.val_mul,count_mul _ _ t.val.ne_zero
    (x.val ^ n).ne_zero,Units.val_pow_eq_pow_val,count_pow] at hh
  rw [act_count,Units.val_mul,count_mul _ _ x.val.ne_zero y.val.ne_zero,hy,hy,← hh]
  simpa only [add_comm] using Int.add_mul_ediv_left (count L (σ • w) t.val.val) (count L (σ • w) x.val.val) hn

set_option maxHeartbeats 1300000 in
lemma vanishing (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ) :
    Subsingleton (Rep.FiniteCyclicGroup.subCompNormHom (idealRepSupportedAbove L P) σ).homology := by
  apply ModuleCat.subsingleton_of_isZero
  rw [← CategoryTheory.ShortComplex.exact_iff_isZero_homology]
  rw [CategoryTheory.ShortComplex.moduleCat_exact_iff]
  intro a ha
  let x := (show Additive (idealGroupSupportedAbove L P) from a).toMul
  change (Rep.ofMulDistribMulAction Gal(L/K) (idealGroupSupportedAbove L P)).norm.hom
    (Additive.ofMul x) = 0 at ha
  rw [norm_prod] at ha
  obtain ⟨y,hy⟩ := solve P σ hσ x (congrArg Additive.toMul ha)
  exact ⟨Additive.ofMul y,congrArg Additive.ofMul hy⟩

end FractionalIdeal.NFSup
