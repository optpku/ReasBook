/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Remark_4_135_ConjInv
public import Mathlib.NumberTheory.Real.Irrational
public import NumberFields_Keune_2023.Ch4.Definition_4_105
public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import NumberFields_Keune_2023.Ch4.Example_4_116_Reduced
public import Mathlib.Logic.Relation

@[expose] public section

noncomputable section

namespace RealQuadratic

instance instOrbitSetoid (m : ℕ) : Setoid (Reduced (fieldDisc m)) where
  r t t' := Real.TailEquivalent t.toReal t'.toReal
  iseqv := Real.tailEquivalent_equivalence.comap (fun t : Reduced (fieldDisc m) => t.toReal)

def GammaOrbit (m : ℕ) : Type := Quotient (instOrbitSetoid m)

/-- `orbitOf m t` is the `φ`-orbit of the reduced number attached to the reduced triple
`t : Reduced (fieldDisc m)`, i.e. the class of `t` in `GammaOrbit m`. -/
def orbitOf (m : ℕ) (t : Reduced (fieldDisc m)) : GammaOrbit m :=
  Quotient.mk (instOrbitSetoid m) t

/-- Unfolding companion for `orbitOf`: the orbit of a reduced triple is its class under the tail
equivalence setoid `instOrbitSetoid m`. -/
theorem orbitOf_def (m : ℕ) (t : Reduced (fieldDisc m)) :
    orbitOf m t = Quotient.mk (instOrbitSetoid m) t := rfl

theorem orbitOf_eq_iff {m : ℕ} {t t' : Reduced (fieldDisc m)} :
    orbitOf m t = orbitOf m t' ↔ Real.TailEquivalent t.toReal t'.toReal := Quotient.eq

/-- Induction principle for `GammaOrbit m`: to prove a statement about all `φ`-orbits of `Γ_m` it
suffices to prove it for the orbits `orbitOf m t` of all reduced triples of discriminant `D_m`. -/
theorem GammaOrbit.induction_on {m : ℕ} {P : GammaOrbit m → Prop} (q : GammaOrbit m)
    (h : ∀ t : Reduced (fieldDisc m), P (orbitOf m t)) : P q := Quotient.inductionOn q h

/-- The reducedness inequalities put both outer coefficients and the middle coefficient in
a bounded integral interval. Thus the real reduced forms of fixed discriminant are finite. -/
theorem finite_reduced_of_real_bounds (D : ℤ) : Finite (Reduced D) := by
  have upper : Real.sqrt (D:ℝ) < (D.natAbs:ℝ)+2 := by
    apply Real.sqrt_lt' (by positivity) |>.mpr
    have ha : (0:ℝ) ≤ D.natAbs := by positivity
    have hd : (D:ℝ) ≤ (D.natAbs:ℝ) := by
      simpa only [Int.cast_natCast] using (Int.cast_le.mpr (show D≤(D.natAbs:ℤ) from Int.le_natAbs) : (D:ℝ) ≤ ((D.natAbs:ℤ):ℝ))
    nlinarith [sq_nonneg (D.natAbs:ℝ)]
  have bd (t : Reduced D) : t.a.natAbs < D.natAbs+2 ∧ t.b.natAbs < D.natAbs+2 := by
    have ha := t.a_pos
    have hb : t.b < 0 := by exact_mod_cast (show (t.b:ℝ)<0 by linarith [t.reduced_mid,t.reduced_upper])
    have bdr : -(t.b:ℝ) < D.natAbs+2 := by linarith [t.reduced_lower]
    have adr : (t.a:ℝ) < D.natAbs+2 := by linarith [t.reduced_upper,t.reduced_lower]
    have bdz : -t.b < (D.natAbs:ℤ)+2 := by
      apply (Int.cast_lt (R:=ℝ)).mp; simpa using bdr
    have adz : t.a < (D.natAbs:ℤ)+2 := by
      apply (Int.cast_lt (R:=ℝ)).mp; simpa using adr
    omega
  let f : Reduced D → Fin (D.natAbs+2) × Fin (D.natAbs+2) := fun t ↦
    (⟨t.a.natAbs,(bd t).1⟩,⟨t.b.natAbs,(bd t).2⟩)
  apply Finite.of_injective f
  intro γ δ h
  have ha := congrArg (fun u ↦ (u.1:ℕ)) h
  have hb := congrArg (fun u ↦ (u.2:ℕ)) h
  change γ.a.natAbs = δ.a.natAbs at ha
  change γ.b.natAbs = δ.b.natAbs at hb
  have hbneg (t : Reduced D) : t.b < 0 := by
    exact_mod_cast (show (t.b:ℝ)<0 by linarith [t.reduced_mid,t.reduced_upper])
  have aa : γ.a = δ.a := by have := γ.a_pos; have := δ.a_pos; omega
  have bb : γ.b = δ.b := by have := hbneg γ; have := hbneg δ; omega
  have dd := γ.disc_eq.trans δ.disc_eq.symm
  rw [aa,bb] at dd
  have cc : γ.c = δ.c := mul_left_cancel₀ (show (4*δ.a)≠0 by have := δ.a_pos; positivity)
    (by linarith only [dd])
  cases γ; cases δ; congr

/-- An irrational reduced root determines its primitive triple even when the discriminant is
not fundamental. This is needed by the general definition of the class map. -/
theorem Reduced.eq_of_toReal_eq_of_irrational {D : ℤ} (γ δ : Reduced D) (hx : Irrational γ.toReal)
    (heq : γ.toReal = δ.toReal) : γ = δ := by
  have hirr : Irrational (Real.sqrt (D:ℝ)) := by
    rintro ⟨q,hq⟩
    apply hx
    refine ⟨(-(γ.b:ℚ)+q)/(2*(γ.a:ℚ)),?_⟩
    push_cast; rw [hq]; rfl
  have hγ : (γ.a : ℝ) ≠ 0 := by exact_mod_cast γ.a_pos.ne'
  have hδ : (δ.a : ℝ) ≠ 0 := by exact_mod_cast δ.a_pos.ne'
  change (-(γ.b : ℝ)+_)/(2*(γ.a : ℝ)) = (-(δ.b : ℝ)+_)/(2*(δ.a : ℝ)) at heq
  field_simp at heq
  have ha : γ.a = δ.a := by
    by_contra h
    apply hirr
    refine ⟨((δ.a:ℚ)*γ.b-(γ.a:ℚ)*δ.b)/((δ.a:ℚ)-γ.a), ?_⟩
    push_cast
    have hd : (δ.a : ℝ) - γ.a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    apply (div_eq_iff hd).mpr
    linarith only [heq]
  have hb : γ.b = δ.b := by
    rw [ha] at heq
    have hmul : (δ.a : ℝ)*(γ.b:ℝ) = (δ.a : ℝ)*(δ.b:ℝ) := by linarith only [heq]
    exact_mod_cast mul_left_cancel₀ hδ hmul
  have hc : γ.c = δ.c := by
    have eq := γ.disc_eq.trans δ.disc_eq.symm
    rw [ha,hb] at eq
    have eq' : (4*δ.a)*γ.c = (4*δ.a)*δ.c := by linarith only [eq]
    exact mul_left_cancel₀ (by have := δ.a_pos; positivity) eq'
  cases γ; cases δ; congr

/-- One step of the Gauss algorithm acts on the primitive integral polynomial by
substituting X = q + 1/Y, where q is the floor of its reduced root. -/
theorem exists_reduced_gauss (D : ℤ) (t : Reduced D) (hirr : Irrational t.toReal) :
    ∃ u : Reduced D, u.toReal = Real.gaussMap t.toReal ∧
      u.conj=(t.conj-⌊t.toReal⌋)⁻¹ ∧
      u.a= -(t.a*⌊t.toReal⌋^2+t.b*⌊t.toReal⌋+t.c) ∧ u.b= -(2*t.a*⌊t.toReal⌋+t.b) := by
  let q := ⌊t.toReal⌋
  let A := -(t.a*q^2+t.b*q+t.c)
  let B := -(2*t.a*q+t.b)
  have ha : 0 < 2*(t.a:ℝ) := by exact_mod_cast (show (0:ℤ)<2*t.a by linarith [t.a_pos])
  have hγ : 1 < t.toReal := by
    apply (lt_div_iff₀ ha).mpr; linarith [t.reduced_upper]
  have hc₀ : t.conj < 0 := div_neg_of_neg_of_pos (by linarith [t.reduced_lower]) ha
  have hc₁ : -1 < t.conj := (lt_div_iff₀ ha).mpr (by linarith [t.reduced_mid])
  have hq : (1:ℤ) ≤ q := Int.le_floor.mpr (by simpa using hγ.le)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : 0 < t.toReal-(q:ℝ) := by
    apply sub_pos.mpr
    have ht := Int.floor_le t.toReal
    have hn : (q:ℝ)≠t.toReal := by
      intro he
      exact hirr ⟨(q:ℚ),by simpa using he⟩
    exact lt_of_le_of_ne ht hn
  have h₁ : t.toReal-(q:ℝ)<1 := Int.fract_lt_one t.toReal
  have hc : t.conj-(q:ℝ) < -1 := by linarith
  have hplus : 0 < 2*(t.a:ℝ)*q+t.b+Real.sqrt D := by
    have hh := (div_lt_iff₀ ha).mp (show t.conj < (q:ℝ) by linarith)
    linarith
  have hminus : 0 < -(t.b:ℝ)+Real.sqrt D-2*(t.a:ℝ)*q := by
    have hh := (lt_div_iff₀ ha).mp (show (q:ℝ)<t.toReal by linarith)
    linarith
  have hsd : 0 < Real.sqrt (D:ℝ) := by linarith [t.reduced_mid,t.reduced_upper]
  have hd : (t.b:ℝ)^2-4*(t.a:ℝ)*t.c = D := by exact_mod_cast t.disc_eq
  have hsum : (2*(t.a:ℝ)*q+t.b+Real.sqrt D)*(-(t.b:ℝ)+Real.sqrt D-2*(t.a:ℝ)*q) =
      (2*(t.a:ℝ))*(2*(A:ℝ)) := by
    dsimp [A]; push_cast; nlinarith only [hd,Real.sq_sqrt (Real.sqrt_pos.mp hsd).le]
  have hA : 0 < 2*(A:ℝ) := pos_of_mul_pos_right (hsum ▸ mul_pos hplus hminus) ha.le
  have realEq : (-(B:ℝ)+Real.sqrt D)/(2*(A:ℝ))=(t.toReal-q)⁻¹ := by
    apply (div_eq_iff hA.ne').mpr
    apply (eq_inv_mul_iff_mul_eq₀ h₀.ne').mpr
    dsimp [Reduced.toReal,B]; push_cast; field_simp [show (t.a:ℝ)≠0 by exact_mod_cast t.a_pos.ne']
    nlinarith only [hsum]
  have conjEq : (-(B:ℝ)-Real.sqrt D)/(2*(A:ℝ))=(t.conj-q)⁻¹ := by
    apply (div_eq_iff hA.ne').mpr
    apply (eq_inv_mul_iff_mul_eq₀ (show t.conj-q ≠ 0 by linarith)).mpr
    dsimp [Reduced.conj,B]; push_cast; field_simp [show (t.a:ℝ)≠0 by exact_mod_cast t.a_pos.ne']
    nlinarith only [hsum]
  have gr : 1<(-(B:ℝ)+Real.sqrt D)/(2*(A:ℝ)) := by rw [realEq]; exact one_lt_inv₀ h₀ |>.mpr h₁
  have gn : (-(B:ℝ)-Real.sqrt D)/(2*(A:ℝ))<0 := by rw [conjEq]; exact inv_lt_zero.mpr (show t.conj-q < 0 by linarith only [hc])
  have gw : -1<(-(B:ℝ)-Real.sqrt D)/(2*(A:ℝ)) := by
    rw [conjEq]; have hy : 1< -(t.conj-q) := by linarith
    have ht := inv_lt_one_of_one_lt₀ hy
    rw [inv_neg] at ht; linarith
  let u : Reduced D := {
    a := A, b := B, c := -t.a
    a_pos := by exact_mod_cast (show (0:ℝ)<A by linarith)
    isPrimitive := by
      rintro d ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
      change -(t.a*q^2+t.b*q+t.c)=d*x at hx
      change -(2*t.a*q+t.b)=d*y at hy
      apply t.isPrimitive
      · exact ⟨-z,by linear_combination -hz⟩
      · exact ⟨2*q*z-y,by linear_combination -hy+2*q*hz⟩
      · exact ⟨-(q^2*z)+q*y-x,by linear_combination -hx+q*hy-q^2*hz⟩
    disc_eq := by apply Eq.trans _ t.disc_eq; dsimp [A,B]; ring
    reduced_lower := by have hh := (div_lt_iff₀ hA).mp gn; linarith
    reduced_mid := by have hh := (lt_div_iff₀ hA).mp gw; linarith
    reduced_upper := by have hh := (lt_div_iff₀ hA).mp gr; linarith }
  exact ⟨u,realEq,conjEq,rfl,rfl⟩

/-- The embedded reduced root is irrational whenever the radicand is not square. -/
theorem Reduced.irrational_toReal_of_not_isSquare {m : ℕ} (hn : ¬IsSquare m) (t : Reduced (fieldDisc m)) :
    Irrational t.toReal := by
  have hirr : Irrational (Real.sqrt (fieldDisc m:ℝ)) := by
    have hm : Irrational (Real.sqrt (m:ℝ)) := irrational_sqrt_natCast_iff.mpr hn
    unfold fieldDisc; split
    · simpa using hm
    · push_cast
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
        show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
      rintro ⟨q,hq⟩; exact hm ⟨q/2,by push_cast; linarith⟩
  rintro ⟨q,hq⟩
  have ha : (t.a:ℝ)≠0 := by exact_mod_cast t.a_pos.ne'
  have he := (eq_div_iff (by positivity : 2*(t.a:ℝ)≠0)).mp hq
  exact hirr ⟨2*(t.a:ℚ)*q+t.b,by push_cast; linarith only [he]⟩

private lemma nonsquare_of_squarefree_gt_one {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) : ¬IsSquare m := by
  rintro ⟨x,hx⟩
  have hu := Nat.isUnit_iff.mp (hsf x (by rw [hx]))
  simp [hu] at hx; omega

/-- Reversal interchanges the forward and backward Gauss steps on reduced forms. -/
theorem gauss_conjInv_gauss {m : ℕ} (hn : ¬ IsSquare m) (t u : Reduced (fieldDisc m))
    (hr : u.toReal = Real.gaussMap t.toReal) (hc : u.conj = (t.conj - ⌊t.toReal⌋)⁻¹) :
    Real.gaussMap u.conjInv.toReal = t.conjInv.toReal := by
  have ha : 0 < 2*(t.a:ℝ) := by exact_mod_cast (show (0:ℤ)<2*t.a by linarith [t.a_pos])
  have cn : t.conj < 0 := div_neg_of_neg_of_pos (by linarith [t.reduced_lower]) ha
  have cp : -1 < t.conj := (lt_div_iff₀ ha).mpr (by linarith [t.reduced_mid])
  have hi : u.conjInv.toReal=⌊t.toReal⌋-t.conj := by
    rw [Reduced.toReal_conjInv,hc]; simp [div_eq_mul_inv]
  have floor : ⌊(⌊t.toReal⌋:ℝ)-t.conj⌋=⌊t.toReal⌋ := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  rw [hi,Reduced.toReal_conjInv]
  change (((⌊t.toReal⌋:ℝ)-t.conj)-⌊(⌊t.toReal⌋:ℝ)-t.conj⌋)⁻¹ = _
  rw [floor]; simp [div_eq_mul_inv]

theorem gaussMap_mapsTo_Gamma (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) :
    Set.MapsTo Real.gaussMap (Gamma m) (Gamma m) := by
  rintro x ⟨t,rfl⟩
  obtain ⟨u,hu,-⟩ := exists_reduced_gauss _ t (t.irrational_toReal_of_not_isSquare
    (nonsquare_of_squarefree_gt_one hm hsf))
  exact ⟨u,hu⟩

theorem exists_perm_gaussMap_gamma (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) :
    ∃ σ : Equiv.Perm {γ : ℝ // γ ∈ Gamma m},
      ∀ γ : {γ : ℝ // γ ∈ Gamma m}, (σ γ).1 = Real.gaussMap γ.1 := by
  let g : {x:ℝ // x ∈ Gamma m} → {x:ℝ // x ∈ Gamma m} :=
    fun x ↦ ⟨Real.gaussMap x.1,gaussMap_mapsTo_Gamma m hm hsf x.2⟩
  have hn := nonsquare_of_squarefree_gt_one hm hsf
  have sur : Function.Surjective g := by
    rintro ⟨x,⟨t,rfl⟩⟩
    obtain ⟨u,hu,hc,-⟩ := exists_reduced_gauss _ t.conjInv (t.conjInv.irrational_toReal_of_not_isSquare hn)
    refine ⟨⟨u.conjInv.toReal,⟨u.conjInv,rfl⟩⟩,Subtype.ext ?_⟩
    exact (gauss_conjInv_gauss hn t.conjInv u hu hc).trans (congrArg Reduced.toReal (Reduced.conjInv_involutive t))
  letI := finite_reduced_of_real_bounds (fieldDisc m)
  letI : Finite {x : ℝ // x ∈ Gamma m} := Finite.of_surjective (fun t : Reduced (fieldDisc m) ↦
    (⟨t.toReal,t,rfl⟩ : {x : ℝ // x ∈ Gamma m})) (fun ⟨_,t,rfl⟩ ↦ ⟨t,rfl⟩)
  exact ⟨Equiv.ofBijective g ((Finite.surjective_iff_bijective).mp sur),fun _ ↦ rfl⟩

end RealQuadratic
