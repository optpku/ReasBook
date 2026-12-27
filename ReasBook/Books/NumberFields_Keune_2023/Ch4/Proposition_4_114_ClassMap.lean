/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Theorem_1_29
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import NumberFields_Keune_2023.Ch4.Theorem_4_107
public import NumberFields_Keune_2023.Ch4.Proposition_4_114_Orbits
public import NumberFields_Keune_2023.Ch4.Remark_4_135_ConjInv
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

universe u

namespace RealQuadratic

variable {K : Type u} [Field K] [NumberField K]

/-- The element `(1 + β) / 2` of the real quadratic field is integral over `ℤ` when
`(β : K) ^ 2 = m` and `m ≡ 1 (mod 4)`; this is the integrality that makes `ω_m = (1 + √m) / 2`
an element of `ℤ[ω_m] = 𝓞 K`. -/
theorem isIntegral_one_add_sqrt_div_two (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (hm : m % 4 = 1) : IsIntegral ℤ (((β : K) + 1) / 2) := by
  let k := m/4
  have hk : m = 4*k+1 := by dsimp [k]; omega
  have hk' : (m:K)=4*(k:K)+1 := by exact_mod_cast hk
  refine ⟨Polynomial.X^2+(-Polynomial.X-Polynomial.C (k:ℤ)), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    compute_degree
    norm_num
  · simp
    field_simp
    linear_combination hβ + hk'

def omegaOf (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hm : m % 4 = 1) : 𝓞 K :=
  IsIntegralClosure.mk' (𝓞 K) (((β : K) + 1) / 2) (isIntegral_one_add_sqrt_div_two m β hβ hm)

/-- Specification of `omegaOf`: its image in `K` is the explicit element `(1 + β) / 2`.  This is
the form in which downstream statements should use `omegaOf`, rather than unfolding its
construction. -/
theorem algebraMap_omegaOf (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hm : m % 4 = 1) :
    algebraMap (𝓞 K) K (omegaOf m β hβ hm) = ((β : K) + 1) / 2 := IsIntegralClosure.algebraMap_mk' _ _ _

def formGenerator (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (b : ℤ) : 𝓞 K :=
  if hm : m % 4 = 1 then omegaOf m β hβ hm - algebraMap ℤ (𝓞 K) ((b + 1) / 2)
  else β - algebraMap ℤ (𝓞 K) (b / 2)

/-- The case `m ≡ 1 (mod 4)` of `formGenerator`: the generator is `ω_m - (b + 1) / 2`. -/
theorem formGenerator_of_mod_four_eq_one (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (hm : m % 4 = 1) (b : ℤ) :
    formGenerator m β hβ b = omegaOf m β hβ hm - algebraMap ℤ (𝓞 K) ((b + 1) / 2) := dif_pos hm

theorem formGenerator_of_mod_four_ne_one (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (hm : m % 4 ≠ 1) (b : ℤ) :
    formGenerator m β hβ b = β - algebraMap ℤ (𝓞 K) (b / 2) := dif_neg hm

def formIdeal (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (a b : ℤ) : Ideal (𝓞 K) :=
  Ideal.span {algebraMap ℤ (𝓞 K) a, formGenerator m β hβ b}

theorem formIdeal_def (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (a b : ℤ) :
    formIdeal m β hβ a b = Ideal.span {algebraMap ℤ (𝓞 K) a, formGenerator m β hβ b} := rfl

/-- The ideal `ℤa + ℤ((√D_m - b) / 2)` attached to a reduced triple of discriminant `D_m` is
nonzero, hence an element of `(Ideal (𝓞 K))⁰`, the domain of the class map `ClassGroup.mk0`. -/
theorem formIdeal_mem_nonZeroDivisors (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t : Reduced (fieldDisc m)) : formIdeal m β hβ t.a t.b ∈ (Ideal (𝓞 K))⁰ := by
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro hz
  have h : algebraMap ℤ (𝓞 K) t.a ∈ formIdeal m β hβ t.a t.b :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [hz] at h
  have hz' : (t.a : 𝓞 K) = 0 := h
  exact t.a_pos.ne' (by exact_mod_cast hz')

def classOfTriple (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t : Reduced (fieldDisc m)) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨formIdeal m β hβ t.a t.b, formIdeal_mem_nonZeroDivisors m β hβ t⟩

/-- Unfolding companion for `classOfTriple`: the class of a reduced triple is `ClassGroup.mk0` of
its associated nonzero ideal. -/
theorem classOfTriple_def (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t : Reduced (fieldDisc m)) :
    classOfTriple m β hβ t =
      ClassGroup.mk0 ⟨formIdeal m β hβ t.a t.b, formIdeal_mem_nonZeroDivisors m β hβ t⟩ := rfl

/-- The middle integral generator of a primitive form satisfies the equation
obtained by multiplying the normalized quadratic equation by its leading coefficient. -/
theorem formGenerator_quadratic (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t : Reduced (fieldDisc m)) :
    let u := formGenerator m β hβ t.b
    u^2+(t.b:𝓞 K)*u+(t.a:𝓞 K)*t.c = 0 := by
  dsimp only
  apply NumberField.RingOfIntegers.coe_injective
  simp only [map_add,map_pow,map_mul,map_intCast,map_zero]
  have hd : (t.b:K)^2-4*(t.a:K)*t.c=(fieldDisc m:ℤ) := by exact_mod_cast t.disc_eq
  have hdZ := t.disc_eq
  rw [mul_assoc] at hdZ
  have square : (2*algebraMap (𝓞 K) K (formGenerator m β hβ t.b)+(t.b:K))^2 = (fieldDisc m:K) := by
    by_cases hm : m%4 = 1
    · have hD : fieldDisc m=(m:ℤ) := by simp [fieldDisc,hm]
      have hm4 : (m:ℤ)%4 = 1 := by exact_mod_cast hm
      have mod : t.b^2%4 = 1 := by omega
      have odd : t.b%2 = 1 := by
        by_contra! h
        have he : t.b = 2*(t.b/2) := by omega
        have he' : t.b^2 = 4*(t.b/2)^2 := by nth_rw 1 [he]; ring
        omega
      have hh : 2*((t.b+1)/2) = t.b+1 := by omega
      have hc : 2*(((t.b+1)/2:ℤ):K)=(t.b:K)+1 := by exact_mod_cast hh
      have he : 2*algebraMap (𝓞 K) K (formGenerator m β hβ t.b)+(t.b:K)=(β:K) := by
        rw [formGenerator_of_mod_four_eq_one _ _ _ hm,map_sub,algebraMap_omegaOf]
        simp only [eq_intCast,map_intCast]
        linear_combination -hc
      rw [he,hβ]; exact_mod_cast hD.symm
    · have hD : fieldDisc m = 4*(m:ℤ) := by simp [fieldDisc,hm]
      have mod : t.b^2%4 = 0 := by omega
      have even : t.b%2 = 0 := by
        by_contra! h
        have he : t.b = 2*(t.b/2)+1 := by omega
        have he' : t.b^2 = 4*((t.b/2)^2+t.b/2)+1 := by nth_rw 1 [he]; ring
        omega
      have hh : 2*(t.b/2)=t.b := by omega
      have hc : 2*((t.b/2:ℤ):K)=(t.b:K) := by exact_mod_cast hh
      have he : 2*algebraMap (𝓞 K) K (formGenerator m β hβ t.b)+(t.b:K)=2*(β:K) := by
        rw [formGenerator_of_mod_four_ne_one _ _ _ hm,map_sub]
        simp only [eq_intCast,map_intCast]
        linear_combination -hc
      rw [he,mul_pow,hβ]
      norm_num
      exact_mod_cast hD.symm
  linear_combination (square - hd)/4

private theorem primitive_bezout {D : ℤ} (t : Reduced D) :
    ∃ x y z : ℤ, x*t.a+y*t.b+z*t.c = 1 := by
  let d : ℤ := Int.gcd t.a t.b
  let e : ℕ := Int.gcd d t.c
  have he := t.isPrimitive (e:ℤ) ((Int.gcd_dvd_left d t.c).trans (Int.gcd_dvd_left t.a t.b))
    ((Int.gcd_dvd_left d t.c).trans (Int.gcd_dvd_right t.a t.b)) (Int.gcd_dvd_right d t.c)
  have he' : e = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp he
  have hd : d = t.a*Int.gcdA t.a t.b+t.b*Int.gcdB t.a t.b := Int.gcd_eq_gcd_ab _ _
  have eg : (e:ℤ)=d*Int.gcdA d t.c+t.c*Int.gcdB d t.c := Int.gcd_eq_gcd_ab _ _
  rw [he'] at eg
  exact ⟨Int.gcdA t.a t.b*Int.gcdA d t.c,Int.gcdB t.a t.b*Int.gcdA d t.c,Int.gcdB d t.c,
    by rw [hd] at eg ⊢; linear_combination -eg⟩

/-- For the inverse reduced triple the two ideals have principal product.
This proves the inversion assertion on the actual ring of integers. -/
theorem formIdeal_mul_conjInv_eq_span (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t : Reduced (fieldDisc m)) :
    formIdeal m β hβ t.a t.b * formIdeal m β hβ (t.conjInv).a (t.conjInv).b =
      Ideal.span {formGenerator m β hβ t.b} := by
  let u := formGenerator m β hβ t.b
  let I : Ideal (𝓞 K) := Ideal.span {(t.a:𝓞 K),u}
  let J : Ideal (𝓞 K) := Ideal.span {-(t.c:𝓞 K),u}
  have eqn : u^2+(t.b:𝓞 K)*u+(t.a:𝓞 K)*t.c = 0 := formGenerator_quadratic m β hβ t
  have h₁ : (t.a:𝓞 K)∈I := Ideal.subset_span (Set.mem_insert _ _)
  have h₂ : u ∈ I := Ideal.subset_span (by simp)
  have h₃ : -(t.c:𝓞 K)∈J := Ideal.subset_span (Set.mem_insert _ _)
  have h₄ : u ∈ J := Ideal.subset_span (by simp)
  change Ideal.span {(t.a:𝓞 K),u} * Ideal.span {((-t.c:ℤ):𝓞 K),u} = _
  rw [Int.cast_neg]
  change I*J = Ideal.span {u}
  apply le_antisymm
  · change Ideal.span _ * Ideal.span _ ≤ _
    rw [Ideal.span_mul_span,Ideal.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact ⟨u+t.b,by linear_combination -eqn⟩
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have au : (t.a:𝓞 K)*u ∈ I*J := Ideal.mul_mem_mul h₁ h₄
    have cu : (t.c:𝓞 K)*u ∈ I*J := by simpa [mul_comm] using (I*J).neg_mem (Ideal.mul_mem_mul h₂ h₃)
    have bu : (t.b:𝓞 K)*u ∈ I*J := by
      have h := (I*J).sub_mem (Ideal.mul_mem_mul h₁ h₃) (Ideal.mul_mem_mul h₂ h₄)
      convert h using 1
      linear_combination eqn
    obtain ⟨x,y,z,hbez⟩ := primitive_bezout t
    have h : (x:𝓞 K)*((t.a:𝓞 K)*u)+(y:𝓞 K)*((t.b:𝓞 K)*u)+(z:𝓞 K)*((t.c:𝓞 K)*u)∈I*J :=
      (I*J).add_mem ((I*J).add_mem ((I*J).mul_mem_left _ au) ((I*J).mul_mem_left _ bu)) ((I*J).mul_mem_left _ cu)
    have hb : (x:𝓞 K)*t.a+(y:𝓞 K)*t.b+(z:𝓞 K)*t.c = 1 := by exact_mod_cast hbez
    convert h using 1
    linear_combination -u*hb

/-- On representatives the reverse form represents the inverse class. -/
theorem classOfTriple_eq_inv_conjInv (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t : Reduced (fieldDisc m)) :
    classOfTriple m β hβ t = (classOfTriple m β hβ t.conjInv)⁻¹ := by
  unfold classOfTriple
  rw [eq_inv_iff_mul_eq_one, ←map_mul,ClassGroup.mk0_eq_one_iff]
  rw [Submodule.isPrincipal_iff]
  exact ⟨formGenerator m β hβ t.b,formIdeal_mul_conjInv_eq_span m β hβ t⟩

private theorem formGenerator_change_middle (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (a b q : ℤ) : formGenerator m β hβ (-(2*a*q+b)) =
      formGenerator m β hβ b+((a*q+b:ℤ):𝓞 K) := by
  rw [mul_assoc]
  by_cases hm : m%4 = 1
  · simp only [formGenerator,dif_pos hm,eq_intCast]
    have hi : (b+1)/2 - (-(2*(a*q)+b)+1)/2 = a*q+b := by omega
    have hc : (((b+1)/2:ℤ):𝓞 K)-(((-(2*(a*q)+b)+1)/2:ℤ):𝓞 K)=((a*q+b:ℤ):𝓞 K) := by exact_mod_cast hi
    linear_combination hc
  · simp only [formGenerator,dif_neg hm,eq_intCast]
    have hi : b/2 - (-(2*(a*q)+b))/2 = a*q+b := by omega
    have hc : ((b/2:ℤ):𝓞 K)-(((-(2*(a*q)+b))/2:ℤ):𝓞 K)=((a*q+b:ℤ):𝓞 K) := by exact_mod_cast hi
    linear_combination hc

/-- A single continued-fraction shift preserves the ideal class. Multiplying the ideal of the
shifted triple by u−aq gives the original ideal multiplied by the new leading coefficient. -/
theorem classOfTriple_step (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t s : Reduced (fieldDisc m)) (q : ℤ)
    (ha : s.a = -(t.a * q ^ 2 + t.b * q + t.c)) (hb : s.b = -(2 * t.a * q + t.b)) :
    classOfTriple m β hβ t = classOfTriple m β hβ s := by
  let u := formGenerator m β hβ t.b
  let v := u-(t.a:𝓞 K)*q
  have hgen : formGenerator m β hβ s.b = u+((t.a*q+t.b:ℤ):𝓞 K) := by
    rw [hb]; exact formGenerator_change_middle _ _ _ _ _ _
  have eqn := formGenerator_quadratic m β hβ t
  change u^2+(t.b:𝓞 K)*u+(t.a:𝓞 K)*t.c = 0 at eqn
  have prod : v*formGenerator m β hβ s.b=(s.a:𝓞 K)*t.a := by
    rw [hgen,ha]; dsimp [v]; push_cast; linear_combination eqn
  have ha₀ : (s.a:𝓞 K)≠0 := by exact_mod_cast s.a_pos.ne'
  have ht₀ : (t.a:𝓞 K)≠0 := by exact_mod_cast t.a_pos.ne'
  have hv : v ≠ 0 := fun h ↦ (mul_ne_zero ha₀ ht₀) (by rw [←prod,h,zero_mul])
  unfold classOfTriple
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨s.a,v,ha₀,hv,?_⟩
  change Ideal.span {(s.a:𝓞 K)} * Ideal.span {(t.a:𝓞 K),u} =
    Ideal.span {v} * Ideal.span {(s.a:𝓞 K),formGenerator m β hβ s.b}
  have I : Ideal.span {(t.a:𝓞 K),u} = Ideal.span {(t.a:𝓞 K),v} := by
    dsimp [v]; rw [Ideal.span_pair_sub_left_mul]
  rw [I,Ideal.span_mul_span,Ideal.span_mul_span]
  congr 1
  ext z
  simp only [Set.mem_mul,Set.mem_insert_iff,Set.mem_singleton_iff,exists_eq_left]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases hx with rfl|rfl
    · exact ⟨_,Or.inr rfl,prod⟩
    · exact ⟨_,Or.inl rfl,mul_comm _ _⟩
  · rintro ⟨x,hx,rfl⟩
    rcases hx with rfl|rfl
    · exact ⟨_,Or.inr rfl,mul_comm _ _⟩
    · exact ⟨_,Or.inl rfl,prod.symm⟩

private lemma classOfTriple_one_of_square {m : ℕ} (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (hs : IsSquare m) (t : Reduced (fieldDisc m)) : classOfTriple m β hβ t = 1 := by
  obtain ⟨n,hn⟩ := hs
  have hnn : (β:K)^2=(n:K)^2 := by rw [hβ,hn]; push_cast; ring
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (β:K)=(z:K) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hnn with h|h
    · exact ⟨n,by simpa using h⟩
    · exact ⟨-(n:ℤ),by simpa using h⟩
  have hz₂ : z^2=(m:ℤ) := by exact_mod_cast (show (z:K)^2=(m:K) by rwa [←hz])
  obtain ⟨w,hw⟩ : ∃ w : ℤ, formGenerator m β hβ t.b=(w:𝓞 K) := by
    by_cases hm : m%4 = 1
    · have he : z%2 = 1 := by
        have hm' : (m:ℤ)%4 = 1 := by exact_mod_cast hm
        by_contra! h
        have hv : z = 2*(z/2) := by omega
        have hh : z^2 = 4*(z/2)^2 := by nth_rw 1 [hv]; ring
        omega
      have hz' : 2*((z+1)/2)=z+1 := by omega
      have hi : 2*((((z+1)/2):ℤ):K)=(z:K)+1 := by exact_mod_cast hz'
      refine ⟨(z+1)/2-(t.b+1)/2,?_⟩
      apply NumberField.RingOfIntegers.coe_injective
      rw [formGenerator_of_mod_four_eq_one _ _ _ hm]
      rw [map_sub,algebraMap_omegaOf,hz]
      simp only [eq_intCast,map_intCast,Int.cast_sub,map_sub]
      linear_combination -hi/2
    · refine ⟨z-t.b/2,?_⟩
      apply NumberField.RingOfIntegers.coe_injective
      rw [formGenerator_of_mod_four_ne_one _ _ _ hm]
      rw [map_sub]; simp only [eq_intCast,map_intCast,Int.cast_sub,map_sub]
      change (β:K)-_ = _; rw [hz]
  unfold classOfTriple
  apply (ClassGroup.mk0_eq_one_iff _).mpr
  have im : formIdeal m β hβ t.a t.b = Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {t.a,w}) := by
    rw [formIdeal,hw,Ideal.map_span,Set.image_pair]; rfl
  rw [im]
  let J : Ideal ℤ := Ideal.span {t.a,w}
  change (Ideal.map _ J).IsPrincipal
  rw [←Ideal.span_singleton_generator J,Ideal.map_span,Set.image_singleton]
  infer_instance

private theorem classOfTriple_eq_of_iterate {m : ℕ} (hn : ¬IsSquare m) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t : Reduced (fieldDisc m)) (j : ℕ) :
    ∃ s : Reduced (fieldDisc m), s.toReal=(Real.gaussMap^[j]) t.toReal ∧
      classOfTriple m β hβ s = classOfTriple m β hβ t := by
  induction j with
  | zero => exact ⟨t,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨s,hs,hclass⟩ := ih
    obtain ⟨v,hv,-,ha,hb⟩ := exists_reduced_gauss _ s (s.irrational_toReal_of_not_isSquare hn)
    exact ⟨v,by rw [Function.iterate_succ_apply',←hs,hv],
      (classOfTriple_step m β hβ s v _ ha hb).symm.trans hclass⟩

/-- Tail-equivalent reduced triples have the same associated ideal class, so `classOfTriple`
descends to the `φ`-orbits of `Γ_m`.  This is the well-definedness obligation of `classOfOrbit`. -/
theorem classOfTriple_eq_of_tailEquivalent (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    {t t' : Reduced (fieldDisc m)} (h : Real.TailEquivalent t.toReal t'.toReal) :
    classOfTriple m β hβ t = classOfTriple m β hβ t' := by
  by_cases hs : IsSquare m
  · rw [classOfTriple_one_of_square β hβ hs t,classOfTriple_one_of_square β hβ hs t']
  obtain ⟨j,k,hjk⟩ := h
  obtain ⟨u,hu,hc⟩ := classOfTriple_eq_of_iterate hs β hβ t j
  obtain ⟨v,hv,hd⟩ := classOfTriple_eq_of_iterate hs β hβ t' k
  have uv := Reduced.eq_of_toReal_eq_of_irrational u v (u.irrational_toReal_of_not_isSquare hs) (hu.trans (hjk.trans hv.symm))
  exact hc.symm.trans (uv ▸ hd)

/-- `classOfOrbit m β hβ` is the canonical map from the `φ`-orbits of `Γ_m` to the ideal classes
of `𝓞 K`: it sends the orbit of a reduced triple to the class of its associated ideal, which is
well defined by `classOfTriple_eq_of_tailEquivalent`. -/
def classOfOrbit (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) :
    GammaOrbit m → ClassGroup (𝓞 K) :=
  Quotient.lift (classOfTriple m β hβ)
    (fun _ _ h => classOfTriple_eq_of_tailEquivalent m β hβ h)

/-- Computation rule of `classOfOrbit`: on the orbit of a reduced triple it is the class of that
triple.  This is the user-facing entry point to the map. -/
theorem classOfOrbit_mk (m : ℕ) (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (t : Reduced (fieldDisc m)) :
    classOfOrbit m β hβ (orbitOf m t) = classOfTriple m β hβ t := rfl

private theorem exists_sqrt_equiv {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    [Fact (Squarefree (m : ℤ))] [Fact ((m : ℤ) ≠ 1)]
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    ∃ e : QuadraticField (m:ℤ) ≃ₐ[ℚ] K, e (QuadraticField.sqrt (m:ℤ))=(β:K) := by
  let p : Polynomial ℚ := Polynomial.X^2-Polynomial.C (m:ℚ)
  let j : ℚ →ₐ[ℚ] K := Algebra.ofId _ _
  have hroot : p.eval₂ j (β:K)=0 := by simp [p,j,hβ]
  let f : QuadraticField (m:ℤ) →ₐ[ℚ] K := AdjoinRoot.liftAlgHom p j (β:K) hroot
  have hf : f (QuadraticField.sqrt (m:ℤ))=(β:K) := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hr : f.range=⊤ := by
    apply top_unique
    rw [←hgen]
    apply Algebra.adjoin_le
    rintro _ (rfl : _=(β:K))
    exact ⟨_,hf⟩
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective,(AlgHom.range_eq_top f).mp hr⟩,hf⟩

/-- For a quadratic field with a chosen root, the ring of integers has integral
basis 1 and the translated order generator used by the ideal class map. -/
theorem exists_int_add_mul_formGenerator {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤)
    (b : ℤ) (x : 𝓞 K) : ∃ a c : ℤ, x=(a:𝓞 K)+c*formGenerator m β hβ b := by
  letI : Fact (Squarefree (m:ℤ)) := ⟨Int.squarefree_natCast.mpr hsf⟩
  letI : Fact ((m:ℤ)≠1) := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_sqrt_equiv hm hsf β hβ hgen
  let v := e.symm (x:K)
  have hv : IsIntegral ℤ v := (show IsIntegral ℤ (x:K) from x.2).map e.symm
  by_cases h : m%4 = 1
  · have h' : (m:ℤ)%4 = 1 := by exact_mod_cast h
    obtain ⟨a,c,hpar,hv'⟩ := (NumberField.Quadratic.integralClosure_mem_iff_exists_half_add_sqrt (m:ℤ) h' v).mp hv
    have hrep := congrArg e hv'
    change e (e.symm (x:K))=_ at hrep
    simp only [e.apply_symm_apply,map_div₀,map_add,map_mul,eq_intCast,map_intCast,map_ofNat,he] at hrep
    have hpc : (a:K) - c = 2*(((a-c)/2:ℤ):K) := by exact_mod_cast (show a-c = 2*((a-c)/2) by omega)
    refine ⟨(a-c)/2+c*((b+1)/2),c,?_⟩
    apply NumberField.RingOfIntegers.coe_injective
    rw [formGenerator_of_mod_four_eq_one _ _ _ h]
    simp only [map_add,map_mul,map_sub,eq_intCast,map_intCast,Int.cast_add,Int.cast_mul,algebraMap_omegaOf]
    change (x:K)=_
    linear_combination hrep + hpc/2
  · have h' : (m:ℤ)%4 ≠ 1 := by exact_mod_cast h
    obtain ⟨a,c,hv'⟩ := (NumberField.Quadratic.integralClosure_mem_iff_exists_add_sqrt (m:ℤ) h' v).mp hv
    have hrep := congrArg e hv'
    change e (e.symm (x:K))=_ at hrep
    simp only [e.apply_symm_apply,map_add,map_mul,eq_intCast,map_intCast,he] at hrep
    refine ⟨a+c*(b/2),c,?_⟩
    apply NumberField.RingOfIntegers.coe_injective
    rw [formGenerator_of_mod_four_ne_one _ _ _ h]
    simp only [map_add,map_mul,map_sub,eq_intCast,map_intCast,Int.cast_add,Int.cast_mul]
    change (x:K)=_
    linear_combination hrep

/-- The actual integral ideal used in the class map is the rank-two integer lattice
generated by its two displayed generators. -/
theorem formIdeal_restrictScalars_eq_span_pair {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤)
    (t : Reduced (fieldDisc m)) :
    (formIdeal m β hβ t.a t.b).restrictScalars ℤ =
      Submodule.span ℤ ({(t.a:𝓞 K),formGenerator m β hβ t.b}:Set (𝓞 K)) := by
  ext x
  let u := formGenerator m β hβ t.b
  change x ∈ Ideal.span {(t.a:𝓞 K),u} ↔ x ∈ Submodule.span ℤ ({(t.a:𝓞 K),u}:Set (𝓞 K))
  rw [Ideal.mem_span_pair,Submodule.mem_span_pair]
  constructor
  · rintro ⟨r,s,rfl⟩
    obtain ⟨a,b,hr⟩ := exists_int_add_mul_formGenerator hm hsf β hβ hgen t.b r
    obtain ⟨c,d,hs⟩ := exists_int_add_mul_formGenerator hm hsf β hβ hgen t.b s
    have ht : u^2+(t.b:𝓞 K)*u+(t.a:𝓞 K)*t.c = 0 := formGenerator_quadratic m β hβ t
    change r=(a:𝓞 K)+b*u at hr
    change s=(c:𝓞 K)+d*u at hs
    refine ⟨a-d*t.c,b*t.a+c-d*t.b,?_⟩
    rw [hr,hs]; simp only [zsmul_eq_mul]; push_cast; linear_combination -(d:𝓞 K)*ht
  · rintro ⟨r,s,rfl⟩
    exact ⟨r,s,by simp only [zsmul_eq_mul]⟩

/-- Ratios of two integral bases for the same real quadratic lattice have tail-equivalent
continued fractions. Both changes of coordinates are used to certify the determinant is a unit. -/
private theorem tail_of_pair_lattices {U A V B : ℝ} (ha : A ≠ 0) (hb : B ≠ 0)
    (hx : Irrational (U / A)) (hy : Irrational (V / B))
    (span : Submodule.span ℤ ({U, A} : Set ℝ) = Submodule.span ℤ ({V, B} : Set ℝ)) :
    Real.TailEquivalent (U/A) (V/B) := by
  have get {x X Y : ℝ} (h : x ∈ Submodule.span ℤ ({X,Y}:Set ℝ)) :
      ∃ p q : ℤ, (p:ℝ)*X+q*Y = x := by simpa only [Submodule.mem_span_pair,zsmul_eq_mul] using h
  obtain ⟨p,q,hV⟩ := get (show V ∈ Submodule.span ℤ ({U,A}:Set ℝ) by rw [span]; exact Submodule.subset_span (by simp))
  obtain ⟨r,s,hB⟩ := get (show B ∈ Submodule.span ℤ ({U,A}:Set ℝ) by rw [span]; exact Submodule.subset_span (by simp))
  obtain ⟨e,f,hU⟩ := get (show U ∈ Submodule.span ℤ ({V,B}:Set ℝ) by rw [←span]; exact Submodule.subset_span (by simp))
  obtain ⟨g,i,hA⟩ := get (show A ∈ Submodule.span ℤ ({V,B}:Set ℝ) by rw [←span]; exact Submodule.subset_span (by simp))
  have indep (j k : ℤ) (h : (j:ℝ)*U+k*A = 0) : j = 0 ∧ k = 0 := by
    by_cases hj : j = 0
    · subst j; refine ⟨rfl,?_⟩
      have hk : (k:ℝ)=0 := (mul_eq_zero.mp (by simpa using h)).resolve_right ha
      exact_mod_cast hk
    · apply False.elim; apply hx
      refine ⟨-(k:ℚ)/j,?_⟩
      push_cast
      apply (div_eq_div_iff (by exact_mod_cast hj : (j:ℝ)≠0) ha).mpr
      linear_combination -h
  have e1 := indep (e*p+f*r-1) (e*q+f*s) (by push_cast; linear_combination (e:ℝ)*hV+(f:ℝ)*hB+hU)
  have e2 := indep (g*p+i*r) (g*q+i*s-1) (by push_cast; linear_combination (g:ℝ)*hV+(i:ℝ)*hB+hA)
  have det : IsUnit (p*s-q*r) := by
    apply IsUnit.of_mul_eq_one (e*i-f*g)
    calc
      (p*s-q*r)*(e*i-f*g)=(e*p+f*r)*(g*q+i*s)-(g*p+i*r)*(e*q+f*s) := by ring
      _ = 1 := by rw [sub_eq_zero.mp e1.1,e1.2,e2.1,sub_eq_zero.mp e2.2]; norm_num
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![p,q;r,s]
  have hm : IsUnit M.det := by simpa [M,Matrix.det_fin_two] using det
  apply Complex.tailEquivalent_of_isEquivalent hx hy
  refine ⟨Matrix.GeneralLinearGroup.mk'' M hm,?_⟩
  have eq : ((p:ℝ)*(U/A)+q)/((r:ℝ)*(U/A)+s)=V/B := by
    have D : (r:ℝ)*(U/A)+s = B/A := by field_simp; linear_combination hB
    have N : (p:ℝ)*(U/A)+q = V/A := by field_simp; linear_combination hV
    rw [D,N]; field_simp
  change ((p:ℂ)*(↑(U/A):ℂ)+q)/((r:ℂ)*(↑(U/A):ℂ)+s)=(↑(V/B):ℂ)
  exact_mod_cast eq

private theorem scaled_formIdeal_span {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤)
    (φ : 𝓞 K →+* ℝ) (r : 𝓞 K) (t : Reduced (fieldDisc m)) :
    Submodule.span ℤ ({φ (r*formGenerator m β hβ t.b), φ (r*(t.a:𝓞 K))}:Set ℝ)=
      Submodule.span ℤ (φ '' (Ideal.span {r} * formIdeal m β hβ t.a t.b : Ideal (𝓞 K))) := by
  let u := formGenerator m β hβ t.b
  let a : 𝓞 K := t.a
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (h|h)
    · subst_vars; apply Submodule.subset_span
      exact ⟨r*u,Ideal.mem_span_singleton_mul.mpr ⟨u,Ideal.subset_span (by simp [u]),rfl⟩,rfl⟩
    · obtain rfl := h
      apply Submodule.subset_span
      exact ⟨r*a,Ideal.mem_span_singleton_mul.mpr ⟨a,Ideal.subset_span (Set.mem_insert _ _),rfl⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    change y∈(formIdeal m β hβ t.a t.b).restrictScalars ℤ at hy
    rw [formIdeal_restrictScalars_eq_span_pair hm hsf β hβ hgen t] at hy
    obtain ⟨z,w,rfl⟩ := Submodule.mem_span_pair.mp hy
    exact Submodule.mem_span_pair.mpr ⟨w,z,by simp only [zsmul_eq_mul,map_add,map_mul,map_intCast]; ring⟩

/-- The embedding corresponding to the positive square root identifies every reduced
representative's integral basis ratio with the actual reduced real number. -/
private theorem exists_embedding_form_ratio {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    ∃ φ : 𝓞 K →+* ℝ, Function.Injective φ ∧ ∀ t : Reduced (fieldDisc m),
    φ (formGenerator m β hβ t.b) / (t.a:ℝ)=t.toReal := by
  letI : Fact (Squarefree (m:ℤ)) := ⟨Int.squarefree_natCast.mpr hsf⟩
  letI : Fact ((m:ℤ)≠1) := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_sqrt_equiv hm hsf β hβ hgen
  let j : QuadraticField (m:ℤ) →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt (m:ℝ)) <| by
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C]
    simp [Real.sq_sqrt (show 0≤(m:ℝ) by positivity)]
  have hj : j (QuadraticField.sqrt m)=Real.sqrt (m:ℝ) := AdjoinRoot.lift_root _
  let f := j.comp e.symm.toRingHom
  have hf : f (β:K)=Real.sqrt (m:ℝ) := by
    change j (e.symm (β:K))=_
    rw [←he,e.symm_apply_apply,hj]
  let φ := f.comp (algebraMap (𝓞 K) K)
  refine ⟨φ,(f.injective.comp NumberField.RingOfIntegers.coe_injective),?_⟩
  intro t
  have hd := t.disc_eq
  rw [mul_assoc] at hd
  have ha : (t.a:ℝ)≠0 := by exact_mod_cast t.a_pos.ne'
  unfold Reduced.toReal
  by_cases h : m%4 = 1
  · have H : fieldDisc m=(m:ℤ) := by simp [fieldDisc,h]
    have hm4 : (m:ℤ)%4 = 1 := by exact_mod_cast h
    have hodd : t.b%2 = 1 := by
      by_contra! ho
      have z : t.b = 2*(t.b/2) := by omega
      have z' : t.b^2 = 4*(t.b/2)^2 := by nth_rw 1 [z]; ring
      omega
    have hcoeff : 2*((((t.b+1)/2):ℤ):ℝ)=(t.b:ℝ)+1 := by exact_mod_cast (show 2*((t.b+1)/2)=t.b+1 by omega)
    have H' : (fieldDisc m:ℝ)=(m:ℝ) := by exact_mod_cast H
    rw [formGenerator_of_mod_four_eq_one _ _ _ h,H']
    change f (algebraMap (𝓞 K) K (_-_))/_ = _
    rw [map_sub,algebraMap_omegaOf,map_sub,map_div₀,map_add,map_one,map_ofNat,hf]
    simp only [eq_intCast,map_intCast]
    field_simp
    linear_combination -hcoeff
  · have H : fieldDisc m = 4*(m:ℤ) := by simp [fieldDisc,h]
    have heven : t.b%2 = 0 := by
      by_contra! ho
      have z : t.b = 2*(t.b/2)+1 := by omega
      have z' : t.b^2 = 4*((t.b/2)^2+t.b/2)+1 := by nth_rw 1 [z]; ring
      omega
    have hcoeff : 2*(((t.b/2):ℤ):ℝ)=(t.b:ℝ) := by exact_mod_cast (show 2*(t.b/2)=t.b by omega)
    have H' : (fieldDisc m:ℝ)=4*(m:ℝ) := by exact_mod_cast H
    rw [formGenerator_of_mod_four_ne_one _ _ _ h,H']
    change f (algebraMap (𝓞 K) K (_-_))/_ = _
    rw [map_sub,map_sub]
    change (f (β:K)- _)/_ = _
    rw [hf]; simp only [eq_intCast,map_intCast]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
      show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    field_simp
    linear_combination -hcoeff

private theorem tailEquivalent_of_classOfTriple_eq {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤)
    (t s : Reduced (fieldDisc m)) (hc : classOfTriple m β hβ t = classOfTriple m β hβ s) :
    Real.TailEquivalent t.toReal s.toReal := by
  obtain ⟨φ,hφ,hratio⟩ := exists_embedding_form_ratio hm hsf β hβ hgen
  obtain ⟨r,v,hr,hv,hid⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  have hh := congrArg (fun J : Ideal (𝓞 K) ↦ Submodule.span ℤ (φ '' (J:Set (𝓞 K)))) hid
  change Submodule.span ℤ (φ '' (Ideal.span {r} * formIdeal m β hβ t.a t.b : Ideal (𝓞 K)))=
    Submodule.span ℤ (φ '' (Ideal.span {v} * formIdeal m β hβ s.a s.b : Ideal (𝓞 K))) at hh
  rw [←scaled_formIdeal_span hm hsf β hβ hgen φ r t,←scaled_formIdeal_span hm hsf β hβ hgen φ v s] at hh
  have hrs : φ r ≠ 0 := fun h ↦ hr (hφ (h.trans φ.map_zero.symm))
  have hvs : φ v ≠ 0 := fun h ↦ hv (hφ (h.trans φ.map_zero.symm))
  have irr {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) : ¬IsSquare m := by
    rintro ⟨n,he⟩
    have e := Nat.isUnit_iff.mp (hsf n (by rw [he]))
    simp [e] at he; omega
  have scale (z : 𝓞 K) (hz : φ z ≠ 0) (t : Reduced (fieldDisc m)) :
      φ (z*formGenerator m β hβ t.b)/φ (z*(t.a:𝓞 K))=t.toReal := by
    rw [map_mul,map_mul,map_intCast,mul_div_mul_left _ _ hz,hratio]
  have h₁ := scale r hrs t
  have h₂ := scale v hvs s
  have zmem (z : 𝓞 K) (hz : φ z ≠ 0) (t : Reduced (fieldDisc m)) : φ (z*(t.a:𝓞 K))≠0 := by
    rw [map_mul,map_intCast]
    exact mul_ne_zero hz (by exact_mod_cast t.a_pos.ne')
  exact h₁ ▸ h₂ ▸ tail_of_pair_lattices (zmem r hrs t) (zmem v hvs s)
    (h₁ ▸ t.irrational_toReal_of_not_isSquare (irr hm hsf))
    (h₂ ▸ s.irrational_toReal_of_not_isSquare (irr hm hsf)) hh

/-- Fiber characterization of the class map: two reduced triples of discriminant `D_m` lie in the
same ideal class exactly when their numbers are tail equivalent, i.e. the fibers of
`classOfTriple` are precisely the `φ`-orbits of `Γ_m`. -/
theorem classOfTriple_eq_iff_tailEquivalent (m : ℕ) (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) (t t' : Reduced (fieldDisc m)) :
    classOfTriple m β hβ t = classOfTriple m β hβ t' ↔
      Real.TailEquivalent t.toReal t'.toReal :=
  ⟨tailEquivalent_of_classOfTriple_eq hm hsf β hβ hgen t t',classOfTriple_eq_of_tailEquivalent m β hβ⟩

/-- The class map separates the Gauss orbits of reduced triples. -/
theorem classOfOrbit_injective (m : ℕ) (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    Function.Injective (classOfOrbit m β hβ) := by
  intro q q'
  refine Quotient.inductionOn₂ q q' ?_
  intro t s e
  exact orbitOf_eq_iff.mpr (tailEquivalent_of_classOfTriple_eq hm hsf β hβ hgen t s e)

/-- Applying Gauss shifts with digits chosen from the first embedding eventually
separates two distinct irrational embeddings into a reduced pair. -/
theorem exists_reduced_pair_of_complete_quotients (x y : ℕ → ℝ)
    (hx : ∀ n, Irrational (x n)) (hy : ∀ n, Irrational (y n)) (hne : x 0 ≠ y 0)
    (ex : ∀ n, x (n + 1) = (x n - ⌊x n⌋)⁻¹)
    (ey : ∀ n, y (n + 1) = (y n - ⌊x n⌋)⁻¹) :
    ∃ n, 1 < x n ∧ -1 < y n ∧ y n < 0 := by
  have xbig (n : ℕ) : 1 < x (n+1) := by
    rw [ex]
    have h := (Int.floor_le (x n)).lt_of_ne (fun h ↦ (hx n) ⟨⌊x n⌋,by push_cast; exact h⟩)
    exact (one_lt_inv₀ (sub_pos.mpr h)).mpr (by linarith [Int.lt_floor_add_one (x n)])
  have flo (n : ℕ) : (1:ℝ)≤⌊x (n+1)⌋ := by
    exact_mod_cast (Int.le_floor.mpr (show ((1:ℤ):ℝ)≤x (n+1) by simpa using (xbig n).le))
  by_contra! none
  have noyneg (n : ℕ) : 0 < y (n+1) := by
    by_contra! h
    have lt : y (n+1)<0 := lt_of_le_of_ne h (hy _).ne_zero
    have hp : 1<(⌊x (n+1)⌋:ℝ)-y (n+1) := by linarith [flo n]
    have hh := (inv_lt_one₀ (by linarith : 0<(⌊x (n+1)⌋:ℝ)-y (n+1))).mpr hp
    have hn : -1 < y (n+1+1) := by
      rw [ey,←neg_sub (⌊x (n+1)⌋:ℝ) (y (n+1)),inv_neg]; linarith
    have hneg : y (n+1+1)<0 := by
      rw [ey]; exact inv_lt_zero.mpr (by linarith [flo n])
    exact (not_lt_of_ge (none _ (xbig _) hn)) hneg
  have ybig (n : ℕ) : 1 < y (n+1) := by
    have h := noyneg (n+1)
    rw [ey,inv_pos] at h
    linarith [flo n]
  have X (n : ℕ) : x n=(⌊x n⌋:ℝ)+(x (n+1))⁻¹ := by rw [ex,inv_inv]; ring
  have Y (n : ℕ) : y n=(⌊x n⌋:ℝ)+(y (n+1))⁻¹ := by rw [ey,inv_inv]; ring
  let d (n : ℕ) := |x n-y n|
  have small (n : ℕ) : d n < 1 := by
    dsimp [d]
    rw [X n,Y n,add_sub_add_left_eq_sub,abs_lt]
    have u := inv_pos.mpr (show 0 < x (n+1) by linarith [xbig n])
    have v := inv_pos.mpr (show 0 < y (n+1) by linarith [ybig n])
    have w := (inv_lt_one₀ (show 0 < x (n+1) by linarith [xbig n])).mpr (xbig n)
    have t := (inv_lt_one₀ (show 0 < y (n+1) by linarith [ybig n])).mpr (ybig n)
    constructor <;> linarith
  have recurrence (n : ℕ) : d (n+1)=(x (n+1)*y (n+1))*d n := by
    have xx : x (n+1)≠0 := (hx _).ne_zero
    have yy : y (n+1)≠0 := (hy _).ne_zero
    have he : x (n+1)-y (n+1)= -((x (n+1)*y (n+1))*(x n-y n)) := by
      conv_rhs => rw [X n,Y n,add_sub_add_left_eq_sub]
      field_simp; ring
    dsimp [d]
    rw [he,abs_neg,abs_mul,abs_of_pos (mul_pos (by linarith [xbig n]) (by linarith [ybig n]))]
  have growth (n : ℕ) : 4*d n ≤ d (n+2) := by
    have bound (w : ℕ → ℝ) (W : w (n+1)=(⌊x (n+1)⌋:ℝ)+(w (n+2))⁻¹) (hh : 1 < w (n+2)) :
        2 ≤ w (n+1)*w (n+2) := by
      rw [W,add_mul,inv_mul_cancel₀ (show w (n+2)≠0 by linarith)]
      have h := mul_le_mul (flo n) hh.le (by norm_num : (0:ℝ) ≤ 1) (by linarith [flo n])
      linarith
    have xa := bound x (X _) (xbig _)
    have ya := bound y (Y _) (ybig _)
    have h := mul_le_mul xa ya (by norm_num : (0:ℝ)≤2) (by linarith)
    have hz := mul_le_mul_of_nonneg_right h (abs_nonneg (x n-y n))
    rw [recurrence (n+1),recurrence n]
    dsimp [d] at hz ⊢
    nlinarith only [hz]
  have pos : 0 < d 0 := abs_pos.mpr (sub_ne_zero.mpr hne)
  have bound (n : ℕ) : ((n:ℝ)+1)*d 0 ≤ d (2*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := growth (2*n)
      rw [show 2*(n+1)=2*n+2 by omega]
      push_cast
      nlinarith only [h,ih,pos,mul_nonneg (show 0≤(n:ℝ) by positivity) pos.le]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d 0)
  have := (div_lt_iff₀ pos).mp hn
  nlinarith only [this,bound n,small (2*n),pos]

private structure IdealBasisPair (I : Ideal (𝓞 K)) where
  u : 𝓞 K
  v : 𝓞 K
  span_eq : I.restrictScalars ℤ = Submodule.span ℤ ({u,v}:Set (𝓞 K))
  indep : ∀ p q : ℤ, (p:𝓞 K)*u+q*v = 0 → p = 0 ∧ q = 0

private theorem exists_idealBasisPair (I : Ideal (𝓞 K)) (hI : I ≠ 0) (hd : Module.finrank ℚ K = 2) :
    Nonempty (IdealBasisPair I) := by
  classical
  let M := I.restrictScalars ℤ
  have hdim : Module.finrank ℤ M = 2 :=
    (Ideal.finrank_eq_finrank (NumberField.RingOfIntegers.basis K) I hI).trans
      ((NumberField.RingOfIntegers.rank K).trans hd)
  let e := Module.finBasisOfFinrankEq ℤ M hdim
  have hp : Set.range (M.subtype ∘ e) = ({(e 0:𝓞 K),(e 1:𝓞 K)}:Set (𝓞 K)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp
    · rintro (rfl|hx)
      · exact ⟨0,rfl⟩
      · obtain rfl : x=(e 1:𝓞 K) := hx; exact ⟨1,rfl⟩
  refine ⟨⟨e 0,e 1,?_,?_⟩⟩
  · rw [←hp,Set.range_comp,←Submodule.map_span,e.span_eq,Submodule.map_top,Submodule.range_subtype]
  · intro p q h
    have h' : p • e 0+q • e 1 = 0 := Subtype.ext (by simpa [zsmul_eq_mul] using h)
    have h0 := congrArg (fun a ↦ e.repr a 0) h'
    have h1 := congrArg (fun a ↦ e.repr a 1) h'
    simpa [Module.Basis.repr_self] using And.intro h0 h1

private def IdealBasisPair.shift {I : Ideal (𝓞 K)} (b : IdealBasisPair I) (n : ℤ) : IdealBasisPair I where
  u := b.v
  v := b.u-n*b.v
  span_eq := by
    rw [b.span_eq]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · intro x hx
      rcases hx with h|h
      · subst x
        exact Submodule.mem_span_pair.mpr ⟨n,1,by simp [zsmul_eq_mul]⟩
      · obtain rfl := h; exact Submodule.subset_span (Set.mem_insert _ _)
    · intro x hx
      rcases hx with h|h
      · subst x; exact Submodule.subset_span (by simp)
      · obtain rfl := h
        exact Submodule.mem_span_pair.mpr ⟨1,-n,by simp [zsmul_eq_mul,sub_eq_add_neg]⟩
  indep := by
    intro p q h
    have eq := b.indep q (p-q*n) (by push_cast; linear_combination h)
    exact ⟨by simpa [eq.1] using eq.2,eq.1⟩

private theorem IdealBasisPair.v_ne_zero {I : Ideal (𝓞 K)} (b : IdealBasisPair I) : b.v ≠ 0 :=
  fun h ↦ one_ne_zero (b.indep 0 1 (by simp [h])).2

private theorem IdealBasisPair.irrational_ratio {I : Ideal (𝓞 K)} (b : IdealBasisPair I)
    (φ : 𝓞 K →+* ℝ) (hi : Function.Injective φ) : Irrational (φ b.u / φ b.v) := by
  apply (irrational_iff_ne_rational _).mpr
  intro p q hq h
  have hv : φ b.v ≠ 0 := fun e ↦ b.v_ne_zero (hi (e.trans φ.map_zero.symm))
  have hh := (div_eq_div_iff hv (by exact_mod_cast hq : (q:ℝ)≠0)).mp h
  have u : (q:𝓞 K)*b.u+(-p:ℤ)*b.v = 0 := by
    apply hi; simp only [map_add,map_mul,map_intCast,map_zero,Int.cast_neg,map_neg]; linarith only [hh]
  exact hq (b.indep q (-p) u).1

private theorem IdealBasisPair.ratio_shift {I : Ideal (𝓞 K)} (b : IdealBasisPair I)
    (φ : 𝓞 K →+* ℝ) (hi : Function.Injective φ) (n : ℤ) :
    φ (b.shift n).u/φ (b.shift n).v=(φ b.u/φ b.v-n)⁻¹ := by
  have hv : φ b.v ≠ 0 := fun e ↦ b.v_ne_zero (hi (e.trans φ.map_zero.symm))
  change φ b.v/φ (b.u-n*b.v)=_
  rw [map_sub,map_mul,map_intCast,div_sub' hv,inv_div,mul_comm (φ b.v)]

/-- Gauss reduction preserves an integral basis of the ideal throughout. -/
private theorem exists_reduced_idealBasisPair {I : Ideal (𝓞 K)} (b : IdealBasisPair I)
    (φ ψ : 𝓞 K →+* ℝ) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hsep : φ b.u / φ b.v ≠ ψ b.u / ψ b.v) :
    ∃ t : IdealBasisPair I, 1 < φ t.u/φ t.v ∧ -1 < ψ t.u/ψ t.v ∧ ψ t.u/ψ t.v < 0 := by
  let shift (t : IdealBasisPair I) := t.shift ⌊φ t.u/φ t.v⌋
  let B (n : ℕ) := (shift^[n]) b
  let X (n : ℕ) := φ (B n).u/φ (B n).v
  let Y (n : ℕ) := ψ (B n).u/ψ (B n).v
  have step (n) : B (n+1)=(B n).shift ⌊X n⌋ := Function.iterate_succ_apply' _ _ _
  obtain ⟨n,hn⟩ := exists_reduced_pair_of_complete_quotients X Y (fun n ↦ (B n).irrational_ratio φ hφ)
    (fun n ↦ (B n).irrational_ratio ψ hψ) hsep
    (fun n ↦ by dsimp only [X]; rw [step]; exact (B n).ratio_shift _ hφ _)
    (fun n ↦ by dsimp only [Y]; rw [step]; exact (B n).ratio_shift _ hψ _)
  exact ⟨B n,hn⟩

/-- A triple of fundamental discriminant is primitive. In the even-discriminant case,
dividing an even triple by two would make the radicand a discriminant modulo four. -/
theorem primitive_of_fieldDisc {m : ℕ} (hsf : Squarefree m) {a b c : ℤ}
    (hd : b ^ 2 - 4 * a * c = fieldDisc m) {d : ℤ} (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) : IsUnit d := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  have he : fieldDisc m = d^2*(b^2-4*a*c) := by rw [←hd]; ring
  have sf := Int.squarefree_natCast.mpr hsf
  by_cases h : m%4 = 1
  · exact sf d ⟨b^2-4*a*c,by simpa [fieldDisc,h,pow_two] using he⟩
  · have hD : fieldDisc m = 4*(m:ℤ) := by simp [fieldDisc,h]
    have four : m%4 ≠ 0 := by
      intro hz
      exact (by decide : ¬IsUnit (2:ℕ)) (hsf 2 (Nat.dvd_of_mod_eq_zero hz))
    have odd : Odd d := by
      by_contra! hn
      have ev : Even d := Int.not_odd_iff_even.mp hn
      obtain ⟨k,hk⟩ := ev
      have eq : (m:ℤ)=(k*b)^2-4*(k*a)*(k*c) := by
        rw [hD,hk] at he
        nlinarith only [he]
      have mod1 : (m:ℤ)%4=(k*b)^2%4 := by rw [eq,mul_assoc 4]; omega
      have m0 : (m:ℤ)%4 ≠ 0 := by exact_mod_cast four
      have m1 : (m:ℤ)%4 ≠ 1 := by exact_mod_cast h
      have squaremod : ∀ x : ℤ, x^2%4 = 0 ∨ x^2%4 = 1 := by
        intro z
        by_cases h : z%2 = 0
        · left
          have he : z = 2*(z/2) := by omega
          have hs : z^2 = 4*(z/2)^2 := by nth_rw 1 [he]; ring
          omega
        · right
          have he : z = 2*(z/2)+1 := by omega
          have hs : z^2 = 4*((z/2)^2+z/2)+1 := by nth_rw 1 [he]; ring
          omega
      rcases squaremod (k*b) with h|h <;> omega
    have cp : IsCoprime (d^2) (2^2 : ℤ) := (Int.isCoprime_two_right.mpr odd).pow
    have dv : d^2∣(4:ℤ)*(m:ℤ) := by rw [←hD]; exact ⟨_,he⟩
    apply sf d
    simpa [pow_two] using (cp.dvd_of_dvd_mul_left (by norm_num at *; exact dv))

private def orderTrace (m : ℕ) : ℤ := if m%4 = 1 then 1 else 0

private theorem exists_real_embeddings {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    ∃ φ ψ : 𝓞 K →+* ℝ, Function.Injective φ ∧ Function.Injective ψ ∧
      φ (formGenerator m β hβ 0)-ψ (formGenerator m β hβ 0)=Real.sqrt (fieldDisc m:ℝ) ∧
      φ (formGenerator m β hβ 0)+ψ (formGenerator m β hβ 0)=(orderTrace m:ℝ) := by
  letI : Fact (Squarefree (m:ℤ)) := ⟨Int.squarefree_natCast.mpr hsf⟩
  letI : Fact ((m:ℤ)≠1) := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_sqrt_equiv hm hsf β hβ hgen
  have emb (z : ℝ) (hz : z^2=(m:ℝ)) : ∃ f : K →+* ℝ, f (β:K)=z := by
    let j : QuadraticField (m:ℤ) →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) z <| by
      simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C]
      simp [hz]
    have hj : j (QuadraticField.sqrt m)=z := AdjoinRoot.lift_root _
    exact ⟨j.comp e.symm.toRingHom,by change j (e.symm (β:K))=_; rw [←he,e.symm_apply_apply,hj]⟩
  have sq := Real.sq_sqrt (show 0≤(m:ℝ) by positivity)
  obtain ⟨f,hf⟩ := emb _ sq
  obtain ⟨g,hg⟩ := emb (-Real.sqrt (m:ℝ)) (by simpa using sq)
  let ι := algebraMap (𝓞 K) K
  refine ⟨f.comp ι,g.comp ι,f.injective.comp NumberField.RingOfIntegers.coe_injective,
    g.injective.comp NumberField.RingOfIntegers.coe_injective,?_⟩
  by_cases h : m%4 = 1
  · have he : ι (formGenerator m β hβ 0)=((β:K)+1)/2 := by
      rw [formGenerator_of_mod_four_eq_one _ _ _ h]
      simp [ι,algebraMap_omegaOf]
    simp only [RingHom.comp_apply,he,map_div₀,map_add,map_one,map_ofNat,hf,hg]
    constructor <;> simp [fieldDisc,orderTrace,h] <;> ring
  · have he : ι (formGenerator m β hβ 0)=(β:K) := by
      rw [formGenerator_of_mod_four_ne_one _ _ _ h]; simp [ι]
    simp only [RingHom.comp_apply,he,hf,hg]
    simp [fieldDisc,orderTrace,h,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
      show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    ring

private theorem basis_ratios_differ {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤)
    {I : Ideal (𝓞 K)} (b : IdealBasisPair I) (φ ψ : 𝓞 K →+* ℝ)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hsep : φ (formGenerator m β hβ 0) - ψ (formGenerator m β hβ 0) = Real.sqrt (fieldDisc m : ℝ)) :
    φ b.u/φ b.v ≠ ψ b.u/ψ b.v := by
  let W := formGenerator m β hβ 0
  obtain ⟨p,q,hu⟩ := exists_int_add_mul_formGenerator hm hsf β hβ hgen 0 b.u
  obtain ⟨r,s,hv⟩ := exists_int_add_mul_formGenerator hm hsf β hβ hgen 0 b.v
  change b.u=(p:𝓞 K)+q*W at hu
  change b.v=(r:𝓞 K)+s*W at hv
  intro e
  have vf : φ b.v ≠ 0 := fun h ↦ b.v_ne_zero (hφ (h.trans φ.map_zero.symm))
  have vg : ψ b.v ≠ 0 := fun h ↦ b.v_ne_zero (hψ (h.trans ψ.map_zero.symm))
  have h := (div_eq_div_iff vf vg).mp e
  rw [hu,hv] at h
  simp only [map_add,map_mul,map_intCast] at h
  have prod : ((p:ℝ)*s-q*r)*(φ W-ψ W)=0 := by linear_combination -h
  have delta : φ W-ψ W ≠ 0 := by rw [hsep]; exact (Real.sqrt_pos.mpr (by exact_mod_cast fieldDisc_pos hm)).ne'
  have coef : p*s-q*r = 0 := by exact_mod_cast (mul_eq_zero.mp prod).resolve_right delta
  have cc : (p:𝓞 K)*s-q*r = 0 := by exact_mod_cast coef
  have v := b.indep s (-q) (by rw [hu,hv]; push_cast; linear_combination cc)
  have az : s = 0 := v.1
  have bz : q = 0 := by have := v.2; omega
  simp [az,bz] at hu hv
  have u := b.indep r (-p) (by rw [hu,hv]; push_cast; ring)
  exact b.v_ne_zero (by rw [hv,u.1]; simp)

/-- Recover the primitive reduced triple attached to an ideal from its reduced integral basis.
Multiplication by the order generator is an integral matrix on that basis. -/
private theorem exists_reduced_triple_of_idealBasisPair {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) {I : Ideal (𝓞 K)} (t : IdealBasisPair I)
    (φ ψ : 𝓞 K →+* ℝ) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hD : φ (formGenerator m β hβ 0) - ψ (formGenerator m β hβ 0) = Real.sqrt (fieldDisc m : ℝ))
    (hT : φ (formGenerator m β hβ 0) + ψ (formGenerator m β hβ 0) = (orderTrace m : ℝ))
    (hx : 1 < φ t.u / φ t.v) (hy₀ : -1 < ψ t.u / ψ t.v) (hy₁ : ψ t.u / ψ t.v < 0) :
    ∃ γ : Reduced (fieldDisc m), Ideal.span {t.v} * formIdeal m β hβ γ.a γ.b =
      Ideal.span {(γ.a:𝓞 K)} * I := by
  let W := formGenerator m β hβ 0
  have hu : t.u ∈ I := by
    change t.u ∈ I.restrictScalars ℤ
    rw [t.span_eq]; exact Submodule.subset_span (by simp)
  have hv : t.v ∈ I := by
    change t.v ∈ I.restrictScalars ℤ
    rw [t.span_eq]; exact Submodule.subset_span (by simp)
  have mult (z : 𝓞 K) (hz : z ∈ I) : ∃ p q : ℤ, W*z=(p:𝓞 K)*t.u+q*t.v := by
    have h : W*z ∈ I.restrictScalars ℤ := I.mul_mem_left W hz
    rw [t.span_eq] at h
    obtain ⟨p,q,h⟩ := Submodule.mem_span_pair.mp h
    exact ⟨p,q,by simpa [zsmul_eq_mul] using h.symm⟩
  obtain ⟨p,q,huW⟩ := mult _ hu
  obtain ⟨r,s,hvW⟩ := mult _ hv
  let x := φ t.u/φ t.v
  let y := ψ t.u/ψ t.v
  have spec (j : 𝓞 K →+* ℝ) (hj : Function.Injective j) :
      let z := j t.u/j t.v
      j W=(r:ℝ)*z+s ∧ j W*z=(p:ℝ)*z+q := by
    dsimp only
    have jv : j t.v ≠ 0 := fun h ↦ t.v_ne_zero (hj (h.trans j.map_zero.symm))
    have h := congrArg j huW
    have h' := congrArg j hvW
    simp only [map_add,map_mul,map_intCast] at h h'
    constructor <;> field_simp <;> first | linear_combination h | linear_combination h'
  obtain ⟨wx,px⟩ := spec φ hφ
  obtain ⟨wy,py⟩ := spec ψ hψ
  change φ W=(r:ℝ)*x+s at wx
  change ψ W=(r:ℝ)*y+s at wy
  change φ W*x=(p:ℝ)*x+q at px
  change ψ W*y=(p:ℝ)*y+q at py
  change 1 < x at hx
  change -1 < y at hy₀
  change y < 0 at hy₁
  have hxy : 0 < x-y := by linarith
  let b := s-p
  have Dx : (r:ℝ)*(x-y)=Real.sqrt (fieldDisc m:ℝ) := by change φ W-ψ W = _ at hD; linarith only [wx,wy,hD]
  have rr : 0<(r:ℝ) := by
    have hpos : 0 < Real.sqrt (fieldDisc m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast fieldDisc_pos hm)
    exact (mul_pos_iff_of_pos_right hxy).mp (Dx ▸ hpos)
  have eqx : (r:ℝ)*x^2+(b:ℝ)*x-q = 0 := by
    dsimp [b]; push_cast; linear_combination px-x*wx
  have eqy : (r:ℝ)*y^2+(b:ℝ)*y-q = 0 := by
    dsimp [b]; push_cast; linear_combination py-y*wy
  have sum : (r:ℝ)*(x+y)+(b:ℝ)=0 :=
    (mul_eq_zero.mp (show ((r:ℝ)*(x+y)+(b:ℝ))*(x-y)=0 by linear_combination eqx-eqy)).resolve_right hxy.ne'
  have root : 2*(r:ℝ)*x+b = Real.sqrt (fieldDisc m:ℝ) := by linarith only [Dx,sum]
  have discr : b^2-4*r*(-q)=fieldDisc m := by
    have hsq := Real.sq_sqrt (show 0≤(fieldDisc m:ℝ) by exact_mod_cast (fieldDisc_pos hm).le)
    rw [←root] at hsq
    exact_mod_cast (show (b:ℝ)^2-4*(r:ℝ)*(-(q:ℝ))=(fieldDisc m:ℝ) by linear_combination hsq-4*(r:ℝ)*eqx)
  have lower : 0<(b:ℝ)+Real.sqrt (fieldDisc m:ℝ) := by
    nlinarith only [root,sum,mul_neg_of_pos_of_neg rr hy₁]
  have mid : (b:ℝ)+Real.sqrt (fieldDisc m:ℝ)<2*r := by
    nlinarith only [root,sum,mul_pos rr (show 0 < y+1 by linarith)]
  have upper : 2*(r:ℝ)< -(b:ℝ)+Real.sqrt (fieldDisc m:ℝ) := by
    nlinarith only [root,mul_pos rr (show 0 < x-1 by linarith)]
  let γ : Reduced (fieldDisc m) :=
    ⟨r,b,-q,by exact_mod_cast rr,fun _ ↦ primitive_of_fieldDisc hsf discr,discr,lower,mid,upper⟩
  have tr : p+s = orderTrace m := by
    change φ W+ψ W=(orderTrace m:ℝ) at hT
    dsimp [b] at sum; push_cast at sum
    exact_mod_cast (show (p:ℝ)+s=(orderTrace m:ℝ) by linarith only [hT,wx,wy,sum])
  have gen : formGenerator m β hβ b = W-(s:𝓞 K) := by
    by_cases h : m%4 = 1
    · have t1 : p+s = 1 := by simpa [orderTrace,h] using tr
      have bb : (b+1)/2 = s := by dsimp [b]; omega
      simp [W,formGenerator,h,bb]
    · have t0 : p+s = 0 := by simpa [orderTrace,h] using tr
      have bb : b/2 = s := by dsimp [b]; omega
      simp [W,formGenerator,h,bb]
  have uv : t.v*formGenerator m β hβ b=(r:𝓞 K)*t.u := by
    rw [gen]; linear_combination hvW
  have Ieq : I = Ideal.span {t.u,t.v} := by
    apply le_antisymm
    · intro z hz
      change z ∈ I.restrictScalars ℤ at hz
      rw [t.span_eq] at hz
      obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
      exact Ideal.mem_span_pair.mpr ⟨a,b,by simp only [zsmul_eq_mul]⟩
    · apply Ideal.span_le.mpr
      rintro _ (rfl|h)
      · exact hu
      · obtain rfl := h; exact hv
  refine ⟨γ,?_⟩
  change Ideal.span {t.v}*Ideal.span {(r:𝓞 K),formGenerator m β hβ b}=Ideal.span {(r:𝓞 K)}*I
  apply Eq.trans _ (congrArg (fun J : Ideal (𝓞 K) ↦ Ideal.span {(r:𝓞 K)}*J) Ieq.symm)
  rw [Ideal.span_mul_span,Ideal.span_mul_span]
  congr 1
  ext z
  simp only [Set.mem_mul,Set.mem_insert_iff,Set.mem_singleton_iff,exists_eq_left]
  constructor
  · rintro ⟨w,h,rfl⟩
    rcases h with rfl|rfl
    · exact ⟨_,Or.inr rfl,mul_comm _ _⟩
    · exact ⟨_,Or.inl rfl,uv.symm⟩
  · rintro ⟨w,h,rfl⟩
    rcases h with rfl|rfl
    · exact ⟨_,Or.inr rfl,uv⟩
    · exact ⟨_,Or.inl rfl,mul_comm _ _⟩

private theorem surjective_reduced_triples {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K)) (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    Function.Surjective (classOfTriple m β hβ) := by
  intro c
  obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective c
  let I : Ideal (𝓞 K) := J.1
  have hI : I ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp J.2
  letI : Fact (Squarefree (m:ℤ)) := ⟨Int.squarefree_natCast.mpr hsf⟩
  letI : Fact ((m:ℤ)≠1) := ⟨by omega⟩
  obtain ⟨e,-⟩ := exists_sqrt_equiv hm hsf β hβ hgen
  have dim := e.toLinearEquiv.finrank_eq.symm.trans (Algebra.IsQuadraticExtension.finrank_eq_two ℚ (QuadraticField (m:ℤ)))
  obtain ⟨t⟩ := exists_idealBasisPair I hI dim
  obtain ⟨φ,ψ,hφ,hψ,hD,hT⟩ := exists_real_embeddings hm hsf β hβ hgen
  obtain ⟨u,hx,hy,hz⟩ := exists_reduced_idealBasisPair t φ ψ hφ hψ (basis_ratios_differ hm hsf β hβ hgen t φ ψ hφ hψ hD)
  obtain ⟨γ,he⟩ := exists_reduced_triple_of_idealBasisPair hm hsf β hβ u φ ψ hφ hψ hD hT hx hy hz
  exact ⟨γ,ClassGroup.mk0_eq_mk0_iff.mpr ⟨u.v,γ.a,u.v_ne_zero,by exact_mod_cast γ.a_pos.ne',he⟩⟩

/-- Every ideal class of `𝓞 K` has a reduced-triple representative, so the canonical class map
`classOfTriple` is surjective. -/
theorem classOfTriple_surjective (m : ℕ) (hm : 1 < m) (hsf : Squarefree m)
    (β : 𝓞 K) (hβ : (β : K) ^ 2 = (m : K))
    (hgen : Algebra.adjoin ℚ ({(β : K)} : Set K) = ⊤) :
    Function.Surjective (classOfTriple m β hβ) := surjective_reduced_triples hm hsf β hβ hgen

end RealQuadratic
