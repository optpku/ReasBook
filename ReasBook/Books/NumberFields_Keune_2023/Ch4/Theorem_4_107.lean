/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic.LinearCombination
public import NumberFields_Keune_2023.Ch4.Notation_4_41
public import NumberFields_Keune_2023.Ch4.Definition_4_105

@[expose] public section

noncomputable section

namespace Complex

/-- A unimodular change of coordinates on a finite real ratio, with its nonzero
denominator retained so that changes compose even at rational points. -/
private def Rel (x y : ℝ) : Prop := ∃ a b c d : ℤ, IsUnit (a*d-b*c) ∧
  (c:ℝ)*x+d ≠ 0 ∧ ((c:ℝ)*x+d)*y=(a:ℝ)*x+b

private theorem Rel.refl (x : ℝ) : Rel x x := ⟨1,0,0,1,by norm_num,by norm_num,by norm_num⟩

private theorem Rel.symm {x y : ℝ} (hxy : Rel x y) : Rel y x := by
  obtain ⟨a,b,c,d,det,den,h⟩ := hxy
  have hd : (a:ℝ)*d-b*c ≠ 0 := by exact_mod_cast det.ne_zero
  have ht : ((c:ℝ)*x+d)*(-(c:ℝ)*y+a)=(a:ℝ)*d-b*c := by linear_combination -(c:ℝ)*h
  refine ⟨d,-b,-c,a,?_,?_,?_⟩
  · convert det using 1; ring
  · push_cast
    exact fun hz ↦ hd (by rw [←ht,hz,mul_zero])
  · push_cast
    linear_combination -h

private theorem Rel.trans {x y z : ℝ} (hxy : Rel x y) (hyz : Rel y z) : Rel x z := by
  obtain ⟨a,b,c,d,det,den,h⟩ := hxy
  obtain ⟨e,f,g,i,det',den',h'⟩ := hyz
  let A := e*a+f*c
  let B := e*b+f*d
  let C := g*a+i*c
  let D := g*b+i*d
  have he : A*D-B*C=(a*d-b*c)*(e*i-f*g) := by dsimp [A,B,C,D]; ring
  have hh : (C:ℝ)*x+D=((c:ℝ)*x+d)*((g:ℝ)*y+i) := by
    dsimp [C,D]; push_cast; linear_combination -(g:ℝ)*h
  refine ⟨A,B,C,D,he ▸ det.mul det',hh ▸ mul_ne_zero den den',?_⟩
  rw [hh,mul_assoc,h']
  dsimp [A,B]; push_cast; linear_combination (e:ℝ)*h

private theorem Rel.to_equiv {x y : ℝ} (hxy : Rel x y) : IsEquivalent (x:ℂ) (y:ℂ) := by
  obtain ⟨a,b,c,d,det,den,h⟩ := hxy
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a,b;c,d]
  have hdet : IsUnit M.det := by simpa [M,Matrix.det_fin_two] using det
  refine ⟨Matrix.GeneralLinearGroup.mk'' M hdet,?_⟩
  change ((a:ℂ)*(x:ℂ)+b)/((c:ℂ)*(x:ℂ)+d)=(y:ℂ)
  apply (div_eq_iff (by exact_mod_cast den : (c:ℂ)*(x:ℂ)+d ≠ 0)).mpr
  exact_mod_cast (h.symm.trans (mul_comm _ _))

private theorem rel_gauss (x : ℝ) : Rel x (Real.gaussMap x) := by
  by_cases h : x = (⌊x⌋:ℝ)
  · refine ⟨1,-⌊x⌋,0,1,by norm_num,by norm_num,?_⟩
    rw [Real.gaussMap_eq_inv_sub_floor,sub_eq_zero.mpr h,inv_zero]
    push_cast; linarith
  · refine ⟨0,1,1,-⌊x⌋,by norm_num,?_,?_⟩
    · push_cast; simpa [sub_eq_add_neg] using sub_ne_zero.mpr h
    · rw [Real.gaussMap_eq_inv_sub_floor]; push_cast
      simp only [zero_mul,one_mul,zero_add, ←sub_eq_add_neg]; exact mul_inv_cancel₀ (sub_ne_zero.mpr h)

private theorem rel_iter (x : ℝ) (n : ℕ) : Rel x ((Real.gaussMap^[n]) x) := by
  induction n with
  | zero => exact Rel.refl x
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (rel_gauss _)

private theorem tail_shift (x : ℝ) : Real.TailEquivalent x (Real.gaussMap x) := ⟨1,0,rfl⟩

private theorem tail_translate (x : ℝ) (k : ℤ) : Real.TailEquivalent x (x+k) :=
  ⟨1,1,by change (Int.fract x)⁻¹=(Int.fract (x+k))⁻¹; rw [Int.fract_add_intCast]⟩

private theorem tail_inv_pos {x : ℝ} (hx : 0 < x) : Real.TailEquivalent x x⁻¹ := by
  rcases lt_trichotomy x 1 with h|rfl|h
  · exact ⟨1,0,by change (Int.fract x)⁻¹ = x⁻¹; rw [Int.fract_eq_self.mpr ⟨hx.le,h⟩]⟩
  · simpa using Real.TailEquivalent.refl (1:ℝ)
  · refine ⟨0,1,?_⟩
    change x=(Int.fract x⁻¹)⁻¹
    rw [Int.fract_eq_self.mpr ⟨(inv_pos.mpr hx).le,(inv_lt_one₀ hx).mpr h⟩,inv_inv]

private theorem tail_neg (x : ℝ) (hx : Irrational x) : Real.TailEquivalent x (-x) := by
  let t := Int.fract x
  have ht : t ≠ 0 := by
    intro h
    apply hx
    exact ⟨⌊x⌋,by push_cast; exact (sub_eq_zero.mp (show x-(⌊x⌋:ℝ)=0 from h)).symm⟩
  have ht₀ : 0 < t := (Int.fract_nonneg _).lt_of_ne' ht
  have ht₁ : t < 1 := Int.fract_lt_one _
  have hu : 1 < t⁻¹ := (one_lt_inv₀ ht₀).mpr ht₁
  have he : (1-t)⁻¹=(t⁻¹-1)⁻¹+1 := by
    field_simp [ht,sub_ne_zero.mpr ht₁.ne',sub_ne_zero.mpr hu.ne']; ring
  apply (tail_shift x).trans
  apply Real.TailEquivalent.trans _ (tail_shift (-x)).symm
  change Real.TailEquivalent t⁻¹ (Int.fract (-x))⁻¹
  rw [Int.fract_neg ht,he]
  have h₀ : Real.TailEquivalent t⁻¹ (t⁻¹-1) := by simpa [sub_eq_add_neg] using tail_translate t⁻¹ (-1)
  have h₁ := tail_inv_pos (show 0 < t⁻¹-1 by linarith)
  exact (h₀.trans h₁).trans (by simpa using tail_translate (t⁻¹-1)⁻¹ 1)

private theorem tail_inv (x : ℝ) (hx : Irrational x) : Real.TailEquivalent x x⁻¹ := by
  rcases lt_or_gt_of_ne hx.ne_zero with h|h
  · have hinv : Irrational (-x)⁻¹ := (irrational_inv_iff.mpr (irrational_neg_iff.mpr hx))
    exact ((tail_neg x hx).trans (tail_inv_pos (neg_pos.mpr h))).trans (by simpa using tail_neg (-x)⁻¹ hinv)
  · exact tail_inv_pos h

private theorem rat_coeff_unique {x : ℝ} (hx : Irrational x) (a b : ℚ)
    (h : (a : ℝ) * x + b = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · simpa [ha] using h
  · exact False.elim (hx ⟨-b/a,by push_cast; apply (div_eq_iff (by exact_mod_cast ha : (a:ℝ)≠0)).mpr; linarith⟩)

private theorem irr_denom {x : ℝ} (hx : Irrational x) (a b c d : ℤ) (hd : IsUnit (a * d - b * c)) :
    (c:ℝ)*x+d ≠ 0 := by
  intro h
  have e := rat_coeff_unique hx (c:ℚ) (d:ℚ) (by push_cast; exact h)
  have hc : c = 0 := by exact_mod_cast e.1
  have hd' : d = 0 := by exact_mod_cast e.2
  exact hd.ne_zero (by rw [hc,hd']; ring)

private theorem irr_fraction {x : ℝ} (hx : Irrational x) (a b c d : ℤ) (hd : IsUnit (a * d - b * c)) :
    Irrational (((a:ℝ)*x+b)/((c:ℝ)*x+d)) := by
  rintro ⟨q,hq⟩
  have e := (eq_div_iff (irr_denom hx a b c d hd)).mp hq
  have hh := rat_coeff_unique hx (a-q*c) (b-q*d) (by push_cast; linarith only [e])
  have eq : (a:ℚ)*d-b*c = 0 := by linear_combination (d:ℚ)*hh.1-(c:ℚ)*hh.2
  exact hd.ne_zero (by exact_mod_cast eq)

/-- An elementary Euclidean step on the first column of a unimodular matrix replaces
its fractional-linear transform by an integer translate of a reciprocal. -/
private theorem tail_fraction {x : ℝ} (hx : Irrational x) (a b c d : ℤ) (hd : IsUnit (a * d - b * c)) :
    Real.TailEquivalent x (((a:ℝ)*x+b)/((c:ℝ)*x+d)) := by
  by_cases hc : c = 0
  · subst c
    have unit : IsUnit (a*d) := by simpa using hd
    rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left unit) with ha|ha <;>
      rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right unit) with h|h
    · subst a; subst d; simpa using tail_translate x b
    · subst a; subst d; simpa [div_neg,neg_add_rev,add_comm] using (tail_neg x hx).trans (tail_translate (-x) (-b))
    · subst a; subst d; simpa using (tail_neg x hx).trans (tail_translate (-x) b)
    · subst a; subst d; simpa [div_neg,neg_add_rev,add_comm] using tail_translate x (-b)
  · let q := a/c
    let r := a%c
    let s := b-q*d
    have ha : r+q*c = a := Int.emod_add_ediv_mul a c
    have hd' : IsUnit (c*s-d*r) := by
      have h : c*s-d*r= -(a*d-b*c) := by dsimp [s]; linear_combination -d*ha
      simpa [h] using hd.neg
    let z := ((c:ℝ)*x+d)/((r:ℝ)*x+s)
    have hr := tail_fraction hx c d r s hd'
    have hz : Irrational z := irr_fraction hx c d r s hd'
    have e : ((a:ℝ)*x+b)/((c:ℝ)*x+d)=z⁻¹+q := by
      have haR : (r:ℝ)+(q:ℝ)*c = a := by exact_mod_cast ha
      have den := irr_denom hx a b c d hd
      dsimp [z]; rw [inv_div,div_eq_iff den,add_mul,div_mul_cancel₀ _ den]
      dsimp [s]; push_cast
      linear_combination -x*haR
    rw [e]
    exact (hr.trans (tail_inv z hz)).trans (tail_translate _ _)
termination_by c.natAbs
decreasing_by
  have hn := Int.emod_nonneg a hc
  have hl := Int.emod_lt_abs a hc
  exact_mod_cast (show ((a%c).natAbs:ℤ)<(c.natAbs:ℤ) by
    rw [Int.natAbs_of_nonneg hn,Int.natCast_natAbs]; exact hl)

theorem isEquivalent_gaussMap (x : ℝ) : IsEquivalent ((Real.gaussMap x : ℝ) : ℂ) (x : ℂ) := (rel_gauss x).symm.to_equiv

/-- Iterate form of `Complex.isEquivalent_gaussMap`: if two Gauss-map iterates of `x` and `y`
agree, the numbers are `GL₂(ℤ)`-equivalent. This is the bridge that consumes the existential
defining `Real.TailEquivalent`. -/
theorem isEquivalent_gaussMap_iterate {x y : ℝ} (k n : ℕ)
    (h : (Real.gaussMap^[k]) x = (Real.gaussMap^[n]) y) :
    IsEquivalent (x : ℂ) (y : ℂ) := (rel_iter x k).trans (h ▸ (rel_iter y n).symm) |>.to_equiv

theorem isEquivalent_of_tailEquivalent {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    (h : Real.TailEquivalent x y) : IsEquivalent (x : ℂ) (y : ℂ) := by obtain ⟨k,n,e⟩ := h; exact isEquivalent_gaussMap_iterate k n e

theorem tailEquivalent_of_isEquivalent {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    (h : IsEquivalent (x : ℂ) (y : ℂ)) : Real.TailEquivalent x y := by
  obtain ⟨A,e⟩ := h
  have hd : IsUnit (A 0 0*A 1 1-A 0 1*A 1 0) := by
    simpa only [Matrix.det_fin_two] using Matrix.isUnits_det_units A
  have he : ((A 0 0:ℝ)*x+A 0 1)/((A 1 0:ℝ)*x+A 1 1)=y := by
    apply Complex.ofReal_injective
    push_cast
    exact e
  rw [←he]; exact tail_fraction hx _ _ _ _ hd

theorem isEquivalent_iff_tailEquivalent (x y : ℝ) (hx : Irrational x) (hy : Irrational y) :
    IsEquivalent (x : ℂ) (y : ℂ) ↔ Real.TailEquivalent x y := ⟨tailEquivalent_of_isEquivalent hx hy,isEquivalent_of_tailEquivalent hx hy⟩

end Complex
