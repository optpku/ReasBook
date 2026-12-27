/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_48_LogLimit

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain Filter Topology
namespace NumberField.Modulus.NFDensity
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

variable (X : Subgroup (DirichletChar K M)) (C : M.RayClassGroup)

def shifted : Set (Ideal (𝓞 K)) :=
  {p | p.IsMaximal ∧ ∃ P : (Ideal (𝓞 K))⁰, P.val = p ∧
    ∃ h : FractionalIdeal.mk0 K P ∈ M.coprimeSubgroup,
      ∀ χ : X, χ.val (idealClass M P h) = χ.val C}

set_option maxHeartbeats 1800000 in
lemma shifted_iff (p : (Ideal (𝓞 K))⁰) (hp : p.val.IsMaximal) :
    p.val ∈ shifted M X C ↔
      ∃ h : FractionalIdeal.mk0 K p ∈ M.coprimeSubgroup,
        ∀ χ : X, χ.val (idealClass M p h) = χ.val C := by
  constructor
  · rintro ⟨_,q,hq,h⟩
    obtain rfl : q = p := Subtype.ext hq
    exact h
  · exact fun h => ⟨hp,p,rfl,h⟩

variable [Fintype X]

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma shifted_coeff (p : (Ideal (𝓞 K))⁰) (hp : p.val.IsMaximal) :
    ∑ χ : X, (χ.val C : ℂ)⁻¹ * dirichletCharCoeff M χ.val p =
      if p.val ∈ shifted M X C then (Nat.card X : ℂ) else 0 := by
  simp only [dirichletCharCoeff]
  by_cases h : FractionalIdeal.mk0 K p ∈ M.coprimeSubgroup
  · have ho := ortho M X (idealClass M p h / C)
    simp only [map_div,div_eq_one,_root_.Units.val_div_eq_div_val] at ho
    simpa [h,shifted_iff M X C p hp,div_eq_mul_inv,mul_comm] using ho
  · have hn : p.val ∉ shifted M X C := fun he => h ((shifted_iff M X C p hp).mp he).choose
    simp [h,hn]

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma shifted_sum (s : ℝ) (hs : 1 < s) :
    ∑ χ : X, ((χ.val C : ℂ)⁻¹ * primes M χ.val s).re = (Nat.card X : ℝ) * primeDirichletSeries K (shifted M X C) s := by
  let B := {p : (Ideal (𝓞 K))⁰ // p.val.IsMaximal}
  let P := shifted M X C
  let S : Set B := {p | p.val.val ∈ P}
  let A := {p : P // p.val ∈ (Ideal (𝓞 K))⁰}
  let e : S ≃ A :=
    { toFun := fun p => ⟨⟨p.val.val.val,p.property⟩,p.val.val.property⟩
      invFun := fun p => ⟨⟨⟨p.val.val,p.property⟩,p.val.property.1⟩,p.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f (p : B) := (1 : ℂ) / (Ideal.absNorm p.val.val : ℂ) ^ (s:ℂ)
  have hsub : (∑' p : B,S.indicator f p) = (primeDirichletSeries K P s : ℂ) := by
    rw [← tsum_subtype]
    let g : A → ℂ := fun p => (1 : ℂ) / (Ideal.absNorm p.val.val : ℂ) ^ (s:ℂ)
    exact (e.tsum_eq g).trans (restrict K (fun p : P => p.val) s hs)
  let u (χ : X) (p : B) := (χ.val C : ℂ)⁻¹ * Ideal.characterPrimeTerm (dirichletCharCoeff M χ.val) s p
  have hu : ∀ χ ∈ Finset.univ, Summable (u χ) := fun χ _ =>
    (((Ideal.idealCharacter_series_eulerProduct _ (ideal_char M χ.val)
      (at_one M χ.val) (s:ℂ) hs).2.1).of_norm).mul_left _
  have he : ∑ χ : X, (χ.val C : ℂ)⁻¹ * primes M χ.val s =
      (Nat.card X : ℂ) * (primeDirichletSeries K P s : ℂ) := by
    unfold primes
    simp_rw [← tsum_mul_left]
    change (∑ χ : X, ∑' p : B, u χ p) = _
    rw [← Summable.tsum_finsetSum hu,← hsub,← tsum_mul_left]
    apply tsum_congr
    intro p
    simp only [u,Ideal.characterPrimeTerm,← mul_div_assoc,← Finset.sum_div,shifted_coeff M X C p.val p.property]
    by_cases hp : p.val.val ∈ shifted M X C
    · simp [S,P,f,hp,div_eq_mul_inv]
    · simp [S,P,f,hp]
  simpa [Complex.re_sum,P] using congrArg Complex.re he

end NumberField.Modulus.NFDensity
