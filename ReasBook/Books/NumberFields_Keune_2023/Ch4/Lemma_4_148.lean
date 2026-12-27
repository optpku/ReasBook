/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Lemma_4_147
public import Mathlib.NumberTheory.Multiplicity
public import NumberFields_Keune_2023.Ch4.Example_4_116_Reduced
public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced
public import NumberFields_Keune_2023.Ch4.Remark_4_136_TypeB
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

namespace RealQuadratic

def IsTypeB2 (γ : ℝ) : Prop := IsTypeB γ ∧ Odd ⌊γ⌋

/-- Unfolding of `RealQuadratic.IsTypeB2`: `γ` is of type `B2` exactly when it is of type `B`
(`Tr γ = ⌊γ⌋`) and `⌊γ⌋` is odd. -/
theorem isTypeB2_def (γ : ℝ) : IsTypeB2 γ ↔ IsTypeB γ ∧ Odd ⌊γ⌋ := Iff.rfl

/-- First projection: a type-`B2` number is of type `B`, i.e. satisfies the trace condition
`γ + γ' = ⌊γ⌋`. -/
theorem IsTypeB2.isTypeB {γ : ℝ} (h : IsTypeB2 γ) : IsTypeB γ := h.1

theorem IsTypeB2.odd_floor {γ : ℝ} (h : IsTypeB2 γ) : Odd ⌊γ⌋ := h.2

private def b2Scale (m : ℕ) : ℤ := if m % 4 = 1 then 1 else 2

private lemma b2Scale_pos (m : ℕ) : 0 < b2Scale m := by unfold b2Scale; split <;> decide

private lemma sqrt_fieldDisc_b2Scale (m : ℕ) :
    Real.sqrt (fieldDisc m : ℝ) = (b2Scale m : ℝ) * Real.sqrt (m:ℝ) := by
  unfold fieldDisc b2Scale; split
  · simp
  · push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt (4:ℝ) = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]

private lemma mod_four_odd_square_difference (d k s : ℤ) (hs : Odd s) :
    ((d*k)%4 = 1 → (d*s^2-k)%4 = 0) ∧ ((d*k)%4 = 3 → (d*s^2-k)%4 = 2) := by
  have hd := Int.emod_lt_of_pos d (by decide : (0:ℤ)<4)
  have hk := Int.emod_lt_of_pos k (by decide : (0:ℤ)<4)
  have hd₀ := Int.emod_nonneg d (by decide : (4:ℤ)≠0)
  have hk₀ := Int.emod_nonneg k (by decide : (4:ℤ)≠0)
  have hr : (d*s^2-k)%4 = (d%4-k%4)%4 := by
    rw [Int.sub_emod,Int.mul_emod,Int.sq_mod_four_eq_one_of_odd hs]; simp
  rw [hr,Int.mul_emod]
  interval_cases a : d%4 <;> interval_cases b : k%4 <;> decide

private lemma b2_integral_coeff {m d k : ℕ} (hk : m = d * k) (hsf : Squarefree m)
    (h₄ : m % 4 = 1 ∨ m % 4 = 3) {s : ℤ} (hs : Odd s) :
    ∃ c : ℤ, (b2Scale m*d*s)^2-4*(b2Scale m*d)*c = fieldDisc m ∧
      IsCoprime (b2Scale m*d) c := by
  have hcop := (Nat.coprime_of_squarefree_mul (hk ▸ hsf)).isCoprime
  have hm : (m:ℤ) = (d:ℤ)*k := by exact_mod_cast hk
  have primitive {l c : ℤ} (hr : (d:ℤ)*s^2 - k = l*c) : IsCoprime (d:ℤ) c := by
    obtain ⟨u,v,huv⟩ := hcop
    refine ⟨u+v*s^2,-v*l, ?_⟩
    nlinarith only [huv, congrArg (· * v) hr]
  rcases h₄ with h₁ | h₃
  · have hmod : ((d:ℤ)*k)%4 = 1 := by rw [← hm]; exact_mod_cast h₁
    have hr := (mod_four_odd_square_difference d k s hs).1 hmod
    obtain ⟨c,hc⟩ := Int.dvd_of_emod_eq_zero hr
    rw [fieldDisc,if_pos h₁,b2Scale,if_pos h₁,one_mul]
    exact ⟨c, by nlinarith only [hm, congrArg (· * (d:ℤ)) hc], primitive hc⟩
  · have hmod : ((d:ℤ)*k)%4 = 3 := by rw [← hm]; exact_mod_cast h₃
    have hr := (mod_four_odd_square_difference d k s hs).2 hmod
    let v := ((d:ℤ)*s^2-k)/4
    have hc : (d:ℤ)*s^2-k = 2*(2*v+1) := by dsimp [v]; omega
    have h₂ : IsCoprime (2:ℤ) (2*v+1) := ⟨-v,1,by ring⟩
    have hn : m%4 ≠ 1 := by omega
    rw [fieldDisc,if_neg hn,b2Scale,if_neg hn]
    refine ⟨2*v+1, ?_, h₂.mul_left (primitive hc)⟩
    nlinarith only [hm, congrArg (· * (d:ℤ)) hc]

private lemma card_typeB2_zero {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h2 : m % 4 = 2) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} = 0 := by
  letI : IsEmpty {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} := ⟨fun ⟨γ,hγ⟩ ↦ by
    obtain ⟨q,hq⟩ := hγ.2
    have htr := γ.trace_toReal hm hsf
    have he := hγ.1
    change γ.toReal + RealQuadratic.conj γ.toReal = (⌊γ.toReal⌋ : ℝ) at he
    rw [htr,hq] at he
    have ha : (γ.a : ℝ) ≠ 0 := by exact_mod_cast γ.a_pos.ne'
    have hc : -γ.b = (2*q+1)*γ.a := by exact_mod_cast (div_eq_iff ha).mp he
    have hb : γ.b = -(2*q+1)*γ.a := by linarith
    have hd : γ.b^2 - 4*γ.a*γ.c = 4*(m:ℤ) :=
      γ.disc_eq.trans (if_neg (show m%4 ≠ 1 by omega))
    rw [hb] at hd
    have hp : Odd (2*q+1) := ⟨q,rfl⟩
    have hdiv : Even γ.a := by
      by_contra h
      have ho := Int.not_even_iff_odd.mp h
      have hs := Int.sq_mod_four_eq_one_of_odd (hp.neg.mul ho)
      have hdvd : (4:ℤ) ∣ (-(2*q+1)*γ.a)^2 :=
        ⟨(m:ℤ)+γ.a*γ.c, by linarith only [hd]⟩
      have := Int.emod_eq_zero_of_dvd hdvd
      omega
    obtain ⟨d,hda⟩ := hdiv
    have hm' : (m : ℤ) = d^2 * (2*q+1)^2 - 2*d*γ.c := by
      rw [hda] at hd; nlinarith only [hd]
    have hdEven : Even d := by
      by_contra hh
      have ho := Int.not_even_iff_odd.mp hh
      have hoff : Odd (m:ℤ) := by
        rw [hm']
        exact ((ho.pow (n := 2)).mul (hp.pow (n := 2))).sub_even ⟨d*γ.c, by ring⟩
      obtain ⟨v,hv⟩ := hoff
      omega
    obtain ⟨v,hv⟩ := hdEven
    have h4 : (4:ℤ) ∣ m := by
      refine ⟨v^2*(2*q+1)^2-v*γ.c, ?_⟩
      rw [hm',hv]; ring
    have : (4:ℕ) ∣ m := by exact_mod_cast h4
    omega⟩
  exact Nat.card_of_isEmpty

private lemma b2_coordinates {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h₄ : m % 4 = 1 ∨ m % 4 = 3) (γ : Reduced (fieldDisc m)) (hγ : IsTypeB2 γ.toReal) :
    ∃ d : ℕ, d ∣ m ∧ d^2 < m ∧ γ.a = b2Scale m*d ∧
      γ.b = -γ.a*(2*⌊(1+Real.sqrt (m:ℝ)/d)/2⌋-1) := by
  obtain ⟨q,hq⟩ := hγ.2
  have h := hγ.1
  change γ.toReal + RealQuadratic.conj γ.toReal = (⌊γ.toReal⌋:ℝ) at h
  rw [γ.trace_toReal hm hsf, hq] at h
  have ha : (0:ℝ) < γ.a := by exact_mod_cast γ.a_pos
  have he : -γ.b = (2*q+1)*γ.a := by exact_mod_cast (div_eq_iff ha.ne').mp h
  have hb : γ.b = -γ.a*(2*q+1) := by linarith only [he]
  have hdiv : ∃ d : ℤ, 0 < d ∧ d ∣ (m:ℤ) ∧ γ.a = b2Scale m*d := by
    rcases h₄ with h₁ | h₃
    · have hd : γ.b^2 - 4*γ.a*γ.c = m := γ.disc_eq.trans (if_pos h₁)
      rw [hb] at hd
      exact ⟨γ.a, γ.a_pos, ⟨γ.a*(2*q+1)^2-4*γ.c, by nlinarith only [hd]⟩,
        by simp [b2Scale,h₁]⟩
    · have h₁ : m%4 ≠ 1 := by omega
      have hd : γ.b^2 - 4*γ.a*γ.c = 4*(m:ℤ) := γ.disc_eq.trans (if_neg h₁)
      rw [hb] at hd
      have h₂ : Even γ.a := by
        by_contra hn
        have hodd := Int.not_even_iff_odd.mp hn
        have hsq := Int.sq_mod_four_eq_one_of_odd (hodd.neg.mul (show Odd (2*q+1) from ⟨q,rfl⟩))
        have hdvd : (4:ℤ) ∣ (-γ.a*(2*q+1))^2 :=
          ⟨(m:ℤ)+γ.a*γ.c,by linarith only [hd]⟩
        have := Int.emod_eq_zero_of_dvd hdvd
        omega
      obtain ⟨d,hd'⟩ := h₂
      rw [hd'] at hd
      exact ⟨d,by have := γ.a_pos; omega,
        ⟨d*(2*q+1)^2-2*γ.c,by nlinarith only [hd]⟩,by simp [b2Scale,h₁,hd',two_mul]⟩
  obtain ⟨e,hepos,hedv,heq⟩ := hdiv
  let d := e.natAbs
  have hed : (d:ℤ) = e := Int.natAbs_of_nonneg hepos.le
  have hpos : (0:ℝ) < d := by exact_mod_cast (show (0:ℤ)<d by rwa [hed])
  have haeq : γ.a = b2Scale m*d := by rwa [hed]
  have hre : (γ.a : ℝ) = (b2Scale m : ℝ)*d := by exact_mod_cast haeq
  have ht : (0:ℝ) < b2Scale m := by exact_mod_cast b2Scale_pos m
  let x := (1+Real.sqrt (m:ℝ)/d)/2
  have hval : γ.toReal = (q:ℝ)+x := by
    rw [Reduced.toReal,hb,sqrt_fieldDisc_b2Scale]; push_cast; rw [hre]; dsimp [x]
    field_simp; ring
  have hf : ⌊x⌋ = q+1 := by rw [hval,Int.floor_intCast_add] at hq; omega
  have hgt : 1 < γ.toReal := by
    rw [Reduced.toReal,lt_div_iff₀ (by positivity)]; simpa using γ.reduced_upper
  have hqpos : 0 ≤ q := by
    have hh : (1:ℤ) ≤ ⌊γ.toReal⌋ := Int.le_floor.mpr (by simpa using hgt.le)
    omega
  have hle : (1:ℝ) ≤ x := calc
    _ ≤ (⌊x⌋:ℝ) := by exact_mod_cast (show (1:ℤ)≤⌊x⌋ by omega)
    _ ≤ _ := Int.floor_le _
  have hsd : (d:ℝ) ≤ Real.sqrt m := by
    have : (1:ℝ) ≤ Real.sqrt m / d := by dsimp [x] at hle; linarith
    simpa using (le_div_iff₀ hpos).mp this
  have hs : d^2 ≤ m := by
    have hh := (sq_le_sq₀ hpos.le (Real.sqrt_nonneg _)).mpr hsd
    rw [Real.sq_sqrt (by positivity : (0:ℝ)≤m)] at hh
    exact_mod_cast hh
  refine ⟨d, ?_, lt_of_le_of_ne hs ?_, haeq, ?_⟩
  · exact_mod_cast (show (d:ℤ)∣(m:ℤ) by rwa [hed])
  · intro eq
    have hu := Nat.isUnit_iff.mp (hsf d (dvd_of_eq (by simpa only [sq] using eq)))
    rw [hu] at eq; omega
  · change γ.b = -γ.a*(2*⌊x⌋-1)
    rw [hf,hb]; ring

private lemma exists_typeB2_with_leading_coeff {m d : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h₄ : m % 4 = 1 ∨ m % 4 = 3) (hd : d ∣ m) (hlt : d ^ 2 < m) :
    ∃ γ : Reduced (fieldDisc m), IsTypeB2 γ.toReal ∧ γ.a = b2Scale m*d := by
  obtain ⟨k,hk⟩ := hd
  have hp : 0 < d := Nat.pos_of_ne_zero fun hz ↦ by rw [hz,zero_mul] at hk; omega
  have ha : (0:ℝ)<d := by exact_mod_cast hp
  have ht : (0:ℝ)< b2Scale m := by exact_mod_cast b2Scale_pos m
  let x := (1+Real.sqrt (m:ℝ)/d)/2
  let q := ⌊x⌋
  let s := 2*q-1
  have hs : Odd s := ⟨q-1,by dsimp [s];ring⟩
  obtain ⟨c,hdc,hcop⟩ := b2_integral_coeff hk hsf h₄ hs
  have hsfr : (d:ℝ) < Real.sqrt m := (Real.lt_sqrt ha.le).mpr (by exact_mod_cast hlt)
  have hquot : (1:ℝ) < Real.sqrt m / d := (lt_div_iff₀ ha).mpr (by simpa using hsfr)
  have hx : 1 < x := by dsimp [x]; linarith
  have hqpos : (1:ℤ)≤q := Int.le_floor.mpr (by simpa using hx.le)
  have hxmin : (q:ℝ)<x := by
    apply lt_of_le_of_ne (Int.floor_le _)
    intro heq
    have hrat : (2*(q:ℝ)-1)*(d:ℝ) = Real.sqrt m := by
      apply (eq_div_iff ha.ne').mp
      dsimp [x] at heq; linarith only [heq]
    have hsq : ((2*q-1)*(d:ℤ))^2 = m := by
      have h := congrArg (·^2) hrat
      rw [Real.sq_sqrt (by positivity : (0:ℝ)≤m)] at h; exact_mod_cast h
    let n := ((2*q-1)*(d:ℤ)).natAbs
    have hnat : n^2 = m := by
      apply Nat.cast_injective (R:=ℤ)
      simpa only [n,Nat.cast_pow,Int.natCast_natAbs,sq_abs] using hsq
    have hu := Nat.isUnit_iff.mp (hsf n (dvd_of_eq (by simpa only [sq] using hnat)))
    rw [hu] at hnat; omega
  have hmax := Int.lt_floor_add_one x
  have h₁ : (s:ℝ)*(d:ℝ)<Real.sqrt m := by
    apply (lt_div_iff₀ ha).mp; dsimp [x] at hxmin; dsimp [s]; push_cast; linarith
  have h₂ : Real.sqrt m < ((s:ℝ)+2)*(d:ℝ) := by
    apply (div_lt_iff₀ ha).mp; change x < (q:ℝ)+1 at hmax
    dsimp [x] at hmax; dsimp [s]; push_cast; linarith
  have h₃ : (d:ℝ)*2 < (d:ℝ)*s + Real.sqrt m := by
    have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show (1:ℤ) ≤ s by dsimp [s];omega)
    linarith only [hsfr, mul_le_mul_of_nonneg_left hs1 ha.le]
  let γ : Reduced (fieldDisc m) := {
    a := b2Scale m*d, b := -(b2Scale m*d)*s, c := c
    a_pos := mul_pos (b2Scale_pos m) (by exact_mod_cast hp)
    isPrimitive := fun _ h₁ _ h₂ ↦ hcop.isUnit_of_dvd' h₁ h₂
    disc_eq := by simpa only [neg_mul,even_two.neg_pow] using hdc
    reduced_lower := by
      rw [sqrt_fieldDisc_b2Scale]; push_cast; nlinarith only [mul_lt_mul_of_pos_left h₁ ht]
    reduced_mid := by
      rw [sqrt_fieldDisc_b2Scale]; push_cast; nlinarith only [mul_lt_mul_of_pos_left h₂ ht]
    reduced_upper := by
      rw [sqrt_fieldDisc_b2Scale]; push_cast; nlinarith only [mul_lt_mul_of_pos_left h₃ ht] }
  have hval : γ.toReal = ((q-1:ℤ):ℝ) + x := by
    change (-((-(b2Scale m*d)*s:ℤ):ℝ) + _)/(2*((b2Scale m*d:ℤ):ℝ)) = _
    rw [sqrt_fieldDisc_b2Scale]; dsimp [x,s]; push_cast; field_simp; ring
  have hf : ⌊γ.toReal⌋ = s := by rw [hval,Int.floor_intCast_add]; dsimp [s,q];ring
  refine ⟨γ,⟨?_,hf ▸ hs⟩,rfl⟩
  change γ.toReal + RealQuadratic.conj γ.toReal = (⌊γ.toReal⌋:ℝ)
  rw [γ.trace_toReal hm hsf,hf]
  change -((-(b2Scale m*d)*s:ℤ):ℝ) / ((b2Scale m*d:ℤ):ℝ) = _
  push_cast; field_simp

private lemma bijective_typeB2_leading_coeff {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h₄ : m % 4 = 1 ∨ m % 4 = 3) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} =
      (m.divisors.filter (fun a ↦ a^2 < m)).card := by
  classical
  let S := m.divisors.filter (fun a ↦ a^2 < m)
  have each (d : S) : ∃ γ : Reduced (fieldDisc m), IsTypeB2 γ.toReal ∧ γ.a = b2Scale m*d.val := by
    obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp d.2
    exact exists_typeB2_with_leading_coeff hm hsf h₄ (Nat.mem_divisors.mp hmem).1 hlt
  let f (d : S) : {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} :=
    ⟨(each d).choose,(each d).choose_spec.1⟩
  have hf (d : S) : (f d).1.a = b2Scale m*d.val := (each d).choose_spec.2
  suffices Function.Bijective f by
    exact (Nat.card_congr (Equiv.ofBijective f this)).symm.trans (Nat.card_eq_finsetCard S)
  have ht := (b2Scale_pos m).ne'
  constructor
  · intro d e h
    have h' := congrArg (fun γ : {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} ↦ γ.val.a) h
    change (f d).val.a = (f e).val.a at h'
    rw [hf,hf] at h'
    exact Subtype.ext (by exact_mod_cast mul_left_cancel₀ ht h')
  · intro γ
    obtain ⟨d,hd,hlt,ha,hb⟩ := b2_coordinates hm hsf h₄ γ.1 γ.2
    let d' : S := ⟨d,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,hlt⟩⟩
    refine ⟨d',Subtype.ext ?_⟩
    let δ := (f d').1
    have ha' : δ.a = b2Scale m*d := hf d'
    obtain ⟨e,_,_,hae,hbe⟩ := b2_coordinates hm hsf h₄ δ (f d').2
    have he : e = d := by exact_mod_cast mul_left_cancel₀ ht (hae.symm.trans ha')
    have eqA : δ.a = γ.1.a := ha'.trans ha.symm
    rw [he,eqA,← hb] at hbe
    change δ = γ.1
    apply Reduced.toReal_injective hm hsf
    simp only [Reduced.toReal,eqA,hbe]

theorem card_typeB2 (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} =
      if m % 4 = 2 then 0 else 2 ^ (m.primeFactors.card - 1) := by
  split_ifs with h
  · exact card_typeB2_zero hm hsf h
  · have h₀ : m%4 ≠ 0 := by
      intro h₀
      have := hsf 2 (Nat.dvd_of_mod_eq_zero h₀)
      exact (by decide : ¬ IsUnit (2:ℕ)) this
    exact (bijective_typeB2_leading_coeff hm hsf (by omega)).trans (card_small_divisors_of_squarefree hm hsf)

theorem card_typeB2_of_mod_four_eq_two {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h2 : m % 4 = 2) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} = 0 := card_typeB2_zero hm hsf h2

theorem card_typeB2_of_mod_four_ne_two {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h2 : m % 4 ≠ 2) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB2 γ.toReal} =
      2 ^ (m.primeFactors.card - 1) := by simpa [h2] using card_typeB2 m hm hsf

theorem card_typeB2_gamma (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) :
    (Gamma m ∩ {γ : ℝ | IsTypeB2 γ}).ncard =
      if m % 4 = 2 then 0 else 2 ^ (m.primeFactors.card - 1) := by
  have hi : Gamma m ∩ {γ : ℝ | IsTypeB2 γ} =
      Reduced.toReal '' {t : Reduced (fieldDisc m) | IsTypeB2 t.toReal} := by
    ext x
    constructor
    · rintro ⟨⟨t,rfl⟩,ht⟩
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,rfl⟩,ht⟩
  rw [hi,Set.ncard_image_of_injective _ (Reduced.toReal_injective hm hsf)]
  exact card_typeB2 m hm hsf

end RealQuadratic
