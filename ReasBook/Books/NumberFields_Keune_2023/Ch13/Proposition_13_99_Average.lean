/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_99_Limit

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFDensity
open Filter Topology
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

section
set_option maxHeartbeats 1300000 in
lemma restrict (K : Type u) [Field K] [NumberField K] {ι : Type*}
    (v : ι → Ideal (𝓞 K)) (s : ℝ) (hs : 1 < s) :
    (∑' i : {i : ι // v i ∈ (Ideal (𝓞 K))⁰},
      (1 : ℂ) / ((_root_.Ideal.absNorm (v i.val) : ℂ) ^ (s : ℂ))) =
    ((∑' i : ι, (_root_.Ideal.absNorm (v i) : ℝ) ^ (-s) : ℝ) : ℂ) := by
  let S : Set ι := {i : ι | v i ∈ (Ideal (𝓞 K))⁰}
  let f : ι → ℝ := fun i : ι => (_root_.Ideal.absNorm (v i) : ℝ) ^ (-s)
  have hneg : -s ≠ 0 := by linarith
  have hsupp : Function.support f ⊆ S := by
    intro i hi
    change f i ≠ 0 at hi
    change v i ∈ (Ideal (𝓞 K))⁰
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hzero
    apply hi
    simp [f, hzero, Real.zero_rpow hneg]
  have hsum : (∑' i : S, f i.val) = ∑' i : ι, f i := by
    exact tsum_subtype_eq_of_support_subset hsupp
  change (∑' i : S,
    (1 : ℂ) / ((_root_.Ideal.absNorm (v i.val) : ℂ) ^ (s : ℂ))) =
    ((∑' i : ι, f i : ℝ) : ℂ)
  rw [← hsum, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  dsimp only [f]
  have hn : 0 ≤ (_root_.Ideal.absNorm (v i.val) : ℝ) := by positivity
  rw [Real.rpow_neg hn, Complex.ofReal_inv, Complex.ofReal_cpow hn,
    Complex.ofReal_natCast, one_div]

variable (X : Subgroup (DirichletChar K M)) [Fintype X]

set_option maxHeartbeats 1300000 in
lemma ortho (C : M.RayClassGroup) :
    ∑ χ : X, (χ.val C : ℂ) =
      if ∀ χ : X, χ.val C = 1 then (Nat.card X : ℂ) else 0 := by
  split
  · rename_i h
    simp [h,Nat.card_eq_fintype_card]
  · rename_i h
    push Not at h
    obtain ⟨a,ha⟩ := h
    have hn : (a.val C : ℂ) ≠ 1 := fun e => ha (_root_.Units.ext e)
    have he : (a.val C : ℂ) * ∑ χ : X, (χ.val C : ℂ) = ∑ χ : X, (χ.val C : ℂ) := by
      rw [Finset.mul_sum]
      exact Equiv.sum_comp (Equiv.mulLeft a) (fun χ : X => (χ.val C : ℂ))
    exact (mul_eq_zero.mp (show ((a.val C : ℂ)-1) * ∑ χ : X, (χ.val C : ℂ) = 0 by
      rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)

set_option maxHeartbeats 1300000 in
lemma trivial_iff (p : (Ideal (𝓞 K))⁰) (hp : p.val.IsMaximal) :
    p.val ∈ trivialPrimes X ↔ ∃ h, ∀ χ : X, χ.val (idealClass M p h) = 1 := by
  have lift (I : M.coprimeSubgroup)
      (he : (I.val : FractionalIdeal (𝓞 K)⁰ K) = (p.val : FractionalIdeal (𝓞 K)⁰ K)) :
      I.val = FractionalIdeal.mk0 K p := _root_.Units.ext he
  constructor
  · intro h
    obtain ⟨I,he,_⟩ := h.2 1 X.one_mem
    have hc : FractionalIdeal.mk0 K p ∈ M.coprimeSubgroup := lift I he ▸ I.property
    refine ⟨hc,fun χ => ?_⟩
    obtain ⟨J,hJ,ht⟩ := h.2 χ.val χ.property
    rw [show J = ⟨_,hc⟩ from Subtype.ext (lift J hJ)] at ht
    exact ht
  · rintro ⟨h,hh⟩
    exact ⟨hp,fun χ hχ => ⟨⟨_,h⟩,rfl,hh ⟨χ,hχ⟩⟩⟩

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma coeff (p : (Ideal (𝓞 K))⁰) (hp : p.val.IsMaximal) :
    ∑ χ : X, dirichletCharCoeff M χ.val p =
      if p.val ∈ trivialPrimes X then (Nat.card X : ℂ) else 0 := by
  simp only [dirichletCharCoeff]
  by_cases h : FractionalIdeal.mk0 K p ∈ M.coprimeSubgroup
  · simp [h,ortho M X,trivial_iff M X p hp]
  · have hn : p.val ∉ trivialPrimes X := fun he => h ((trivial_iff M X p hp).mp he).choose
    simp [h,hn]

end

section

variable (X : Subgroup (DirichletChar K M)) [Fintype X]
set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma sum_primes (s : ℝ) (hs : 1 < s) :
    ∑ χ : X, (primes M χ.val s).re = (Nat.card X : ℝ) * primeDirichletSeries K (trivialPrimes X) s := by
  let B := {p : (Ideal (𝓞 K))⁰ // p.val.IsMaximal}
  let P := trivialPrimes X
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
  let u (χ : X) (p : B) := Ideal.characterPrimeTerm (dirichletCharCoeff M χ.val) s p
  have hu : ∀ χ ∈ Finset.univ, Summable (u χ) := fun χ _ =>
    ((Ideal.idealCharacter_series_eulerProduct _ (ideal_char M χ.val)
      (at_one M χ.val) (s:ℂ) hs).2.1).of_norm
  have he : ∑ χ : X, primes M χ.val s =
      (Nat.card X : ℂ) * (primeDirichletSeries K P s : ℂ) := by
    change (∑ χ : X, ∑' p : B, u χ p) = _
    rw [← Summable.tsum_finsetSum hu,← hsub,← tsum_mul_left]
    apply tsum_congr
    intro p
    simp only [u,Ideal.characterPrimeTerm,← Finset.sum_div,coeff M X p.val p.property]
    by_cases hp : p.val.val ∈ trivialPrimes X
    · simp [S,P,f,hp,div_eq_mul_inv]
    · simp [S,P,f,hp]
  simpa [Complex.re_sum,P] using congrArg Complex.re he

end

end NumberField.Modulus.NFDensity
