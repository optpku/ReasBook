/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced
public import NumberFields_Keune_2023.Ch4.Lemma_4_139
public import NumberFields_Keune_2023.Ch4.Lemma_4_144
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Proposition 4.78 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace RealQuadratic

theorem E_eq_card_sqrt_neg_one {m : ℕ} (hsf : Squarefree m) :
    NumberField.E m = Nat.card {x : ZMod m // x*x = -1} := by
  classical
  have hm := hsf.ne_zero
  letI : NeZero m := ⟨hm⟩
  let ideals := {I : Ideal GaussianInt // Submodule.cardQuot I = m}
  have onto (f : GaussianInt →+* ZMod m) : Function.Surjective f := by
    intro u
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective u
    exact ⟨a, map_intCast f a⟩
  let ker (f : GaussianInt →+* ZMod m) : ideals := ⟨RingHom.ker f, by
    change Nat.card (GaussianInt ⧸ RingHom.ker f) = m
    rw [Nat.card_congr (f.quotientKerEquivOfSurjective (onto f)).toEquiv, Nat.card_zmod]⟩
  have hker : Function.Bijective ker := by
    constructor
    · intro f g h
      have e : RingHom.ker f = RingHom.ker g := congrArg Subtype.val h
      apply RingHom.ext
      intro z
      obtain ⟨a,ha⟩ := ZMod.intCast_surjective (f z)
      have hz : z-(a:GaussianInt) ∈ RingHom.ker f := by simp [RingHom.mem_ker,ha]
      rw [e,RingHom.mem_ker,map_sub,map_intCast,sub_eq_zero] at hz
      exact ha.symm.trans hz.symm
    · intro I
      let Q := GaussianInt ⧸ I.1
      have hcard : Nat.card Q = m := I.2
      haveI : Finite Q := Nat.finite_of_card_ne_zero (hcard.trans_ne hm)
      letI : Fintype Q := Fintype.ofFinite Q
      have hF : Fintype.card Q = m := by rwa [← Nat.card_eq_fintype_card]
      have hch : ringChar Q = m := by
        apply Nat.dvd_antisymm
        · have hd : ringChar Q ∣ Fintype.card Q :=
            (CharP.cast_eq_zero_iff Q (ringChar Q) _).mp (Nat.cast_card_eq_zero Q)
          exact hd.trans (dvd_of_eq hF)
        · calc
            m = ∏ p ∈ m.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsf).symm
            _ ∣ ringChar Q := by
              have hc := CharP.char_ne_zero_of_finite Q (ringChar Q)
              apply (Nat.prod_primeFactors_dvd_iff hc).mpr
              intro p hp
              have hprime := Nat.prime_of_mem_primeFactors hp
              haveI : Fact p.Prime := ⟨hprime⟩
              apply Nat.mem_primeFactors.mpr
              exact ⟨hprime, (prime_dvd_char_iff_dvd_card (R:=Q) p).mpr ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_of_eq hF.symm)),hc⟩
      haveI : CharP Q m := Eq.mp (congrArg (CharP Q) hch) (ringChar.charP Q)
      let e : ZMod m ≃+* Q := ZMod.ringEquiv Q hF
      refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I.1),Subtype.ext ?_⟩
      ext z
      change e.symm (Ideal.Quotient.mk I.1 z) = 0 ↔ z ∈ I.1
      rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  rw [NumberField.E_eq_card_ideals hm]
  change Nat.card ideals = _
  rw [← Nat.card_congr (Equiv.ofBijective ker hker)]
  simpa only [Int.cast_neg,Int.cast_one] using Nat.card_congr (Zsqrtd.lift (R := ZMod m) (d := -1)).symm

private abbrev Roots (R : Type*) [Ring R] := {x : R // x*x = -1}

private def rootsEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) : Roots R ≃ Roots S where
  toFun x := ⟨e x, by rw [← e.map_mul,x.prop,map_neg,map_one]⟩
  invFun x := ⟨e.symm x, by rw [← e.symm.map_mul,x.prop,map_neg,map_one]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)

private def rootsProd (R S : Type*) [Ring R] [Ring S] : Roots (R × S) ≃ Roots R × Roots S where
  toFun x := (⟨x.1.1,congrArg Prod.fst x.2⟩,⟨x.1.2,congrArg Prod.snd x.2⟩)
  invFun x := ⟨(x.1.1,x.2.1),Prod.ext x.1.2 x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_roots_of_odd_prime {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hr : IsSquare (-1 : ZMod p)) : Nat.card (Roots (ZMod p)) = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hr
  have hr₀ : r ≠ 0 := by
    intro hz; rw [hz,zero_mul] at hr; simp at hr
  have hp₂ : (2:ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact (Nat.dvd_prime Nat.prime_two).mp hd |>.elim hp.ne_one h₂
  have hrn : r ≠ -r := by
    intro h
    have hzero : (2:ZMod p)*r = 0 := by rw [two_mul]; nth_rw 1 [h]; simp
    exact hr₀ ((mul_eq_zero.mp hzero).resolve_left hp₂)
  let f : Bool → Roots (ZMod p) := fun b ↦
    if b then ⟨r,hr.symm⟩ else ⟨-r,by simpa using hr.symm⟩
  suffices Function.Bijective f by simpa using (Nat.card_congr (Equiv.ofBijective f this)).symm
  constructor
  · intro a b hab
    have eq := congrArg Subtype.val hab
    cases a <;> cases b <;> simp_all [f,Ne.symm hrn]
  · intro z
    have eq : z.1^2 = r^2 := by simpa [sq] using z.2.trans hr
    obtain he|he := sq_eq_sq_iff_eq_or_eq_neg.mp eq
    · exact ⟨true,Subtype.ext he.symm⟩
    · exact ⟨false,Subtype.ext he.symm⟩

private lemma card_roots_two : Nat.card (Roots (ZMod 2)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩,⟨⟨1,by decide⟩⟩⟩
  exact (by decide : ∀ x y : ZMod 2, x*x = -1 → y*y = -1 → x = y) x y x.2 y.2

private lemma card_roots_squarefree {m : ℕ} (hsf : Squarefree m) (hr : IsSquare (-1 : ZMod m)) :
    Nat.card (Roots (ZMod m)) = 2 ^ (m.primeFactors.erase 2).card := by
  induction m using induction_on_primes with
  | zero => exact (hsf.ne_zero rfl).elim
  | one =>
    have hcard : Nat.card (Roots (ZMod 1)) = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨inferInstance, ⟨⟨0,Subsingleton.elim _ _⟩⟩⟩
    simpa using hcard
  | prime_mul p m hp ih =>
    have hcop := Nat.coprime_of_squarefree_mul hsf
    have hm := hsf.of_mul_right
    have hpr := ZMod.isSquare_neg_one_of_dvd (show p ∣ p*m from dvd_mul_right ..) hr
    have hmr := ZMod.isSquare_neg_one_of_dvd (show m ∣ p*m from dvd_mul_left ..) hr
    have he := (rootsEquiv (ZMod.chineseRemainder hcop)).trans (rootsProd _ _)
    rw [Nat.card_congr he,Nat.card_prod,ih hm hmr,
      Nat.primeFactors_mul hp.ne_zero hm.ne_zero,hp.primeFactors,Finset.singleton_union]
    by_cases h₂ : p = 2
    · subst p; rw [card_roots_two,one_mul]; simp
    · have hpm : p ∉ m.primeFactors := fun h ↦ (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
      rw [card_roots_of_odd_prime hp h₂ hpr, Finset.erase_insert_of_ne h₂,
        Finset.card_insert_of_notMem (fun h ↦ hpm (Finset.mem_of_mem_erase h)), pow_succ, mul_comm]

private abbrev Pairs (m : ℕ) := {p : ℕ × ℕ // p.1^2 + p.2^2 = m}

private lemma pair_coprime {m : ℕ} (hsf : Squarefree m) (p : Pairs m) : p.1.1.Coprime p.1.2 := by
  obtain ⟨⟨x,y⟩,h⟩ := p
  change x^2+y^2 = m at h
  change x.Coprime y
  apply Nat.isUnit_iff.mp
  apply hsf
  rw [← h,sq,sq]
  exact dvd_add (mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
    (mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))

private lemma pair_pos {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) (p : Pairs m) :
    0 < p.1.1 ∧ 0 < p.1.2 := by
  obtain ⟨⟨x,y⟩,h⟩ := p
  have hc := pair_coprime hsf (⟨(x,y),h⟩ : Pairs m)
  change x.Coprime y at hc
  change x^2+y^2 = m at h
  change 0 < x ∧ 0 < y
  constructor
  · by_contra! hz
    have he : x = 0 := by omega
    simp [he] at hc
    simp [he,hc] at h; omega
  · by_contra! hz
    have he : y = 0 := by omega
    simp [he] at hc
    simp [he,hc] at h; omega

private def signedNat (s : Bool) (x : ℕ) : ℤ := if s then (x:ℤ) else -(x:ℤ)

private lemma abs_signedNat (s : Bool) (x : ℕ) : (signedNat s x).natAbs = x := by
  cases s <;> simp [signedNat]

private lemma sq_signedNat (s : Bool) (x : ℕ) : signedNat s x ^ 2 = (x:ℤ)^2 := by
  cases s <;> simp [signedNat]

private lemma signedNat_injective {x : ℕ} (hx : 0 < x) : Function.Injective (fun s ↦ signedNat s x) := by
  intro a b h
  cases a <;> cases b <;> simp_all [signedNat]

private lemma signedNat_covers (z : ℤ) : ∃ s, signedNat s z.natAbs = z := by
  by_cases h : 0 ≤ z
  · exact ⟨true,by simp [signedNat,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [signedNat,abs_of_neg (lt_of_not_ge h)]⟩

private lemma card_pairs_eq_E {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) :
    Nat.card (Pairs m) = NumberField.E m := by
  let ZPairs := {p : ℤ × ℤ // p.1^2+p.2^2=(m:ℤ)}
  let f : Pairs m × (Bool × Bool) → ZPairs := fun ⟨p,a,b⟩ ↦
    ⟨(signedNat a p.1.1,signedNat b p.1.2),by
      dsimp; rw [sq_signedNat,sq_signedNat]; exact_mod_cast p.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p,a,b⟩ ⟨q,c,d⟩ h
      have h₁ := congrArg (fun z : ZPairs ↦ z.1.1) h
      have h₂ := congrArg (fun z : ZPairs ↦ z.1.2) h
      change signedNat a p.1.1 = signedNat c q.1.1 at h₁
      change signedNat b p.1.2 = signedNat d q.1.2 at h₂
      have e : p = q := Subtype.ext (Prod.ext (by simpa only [abs_signedNat] using congrArg Int.natAbs h₁)
        (by simpa only [abs_signedNat] using congrArg Int.natAbs h₂))
      subst q
      exact Prod.ext rfl (Prod.ext (signedNat_injective (pair_pos hm hsf p).1 h₁)
        (signedNat_injective (pair_pos hm hsf p).2 h₂))
    · rintro ⟨⟨x,y⟩,h⟩
      change x^2+y^2=(m:ℤ) at h
      have hn : x.natAbs^2+y.natAbs^2 = m := by
        exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2=(m:ℤ) by simpa only [Int.natCast_natAbs,sq_abs] using h)
      obtain ⟨s,hs⟩ := signedNat_covers x
      obtain ⟨t,ht⟩ := signedNat_covers y
      exact ⟨(⟨(x.natAbs,y.natAbs),hn⟩,s,t),Subtype.ext (Prod.ext hs ht)⟩
  change Nat.card (Pairs m) = Nat.card ZPairs / 4
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,Nat.card_prod]
  norm_num

theorem E_eq_pow_card_odd_primeFactors {m : ℕ} (hsf : Squarefree m)
    (hs : ∃ x y : ℕ, m = x ^ 2 + y ^ 2) : NumberField.E m = 2 ^ (m.primeFactors.erase 2).card := by
  obtain ⟨x,y,h⟩ := hs
  have hc := pair_coprime hsf (⟨(x,y),h.symm⟩ : Pairs m)
  exact (E_eq_card_sqrt_neg_one hsf).trans
    (card_roots_squarefree hsf (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime h hc))

private abbrev APairs (m : ℕ) := {p : Pairs m // m%4 = 1 → p.1.1%2 = 0}

private lemma square_residue_four (x : ℕ) :
    x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases r : x % 4 <;> norm_num <;> omega

private lemma A_pair_coordinates {m : ℕ} (γ : Reduced (fieldDisc m)) (hA : IsTypeA γ) :
    let a := γ.a.natAbs
    let b := γ.b.natAbs
    (if m%4 = 1 then 2*a else a)^2 + (if m%4 = 1 then b else b/2)^2 = m ∧
    (m%4 ≠ 1 → b%2 = 0) := by
  dsimp only
  have hc := (isTypeA_iff _).mp hA
  have hdisc : (2*γ.a)^2+γ.b^2 = fieldDisc m := by
    apply Eq.trans _ γ.disc_eq
    rw [hc]; ring
  have hd : (2*(γ.a.natAbs:ℤ))^2+(γ.b.natAbs:ℤ)^2 = fieldDisc m := by
    simpa only [Int.natCast_natAbs,mul_pow,sq_abs] using hdisc
  by_cases h : m%4 = 1
  · replace hd := hd.trans (show fieldDisc m = (m:ℤ) by simp [fieldDisc,h])
    simp only [if_pos h]
    exact ⟨by exact_mod_cast hd,fun hn ↦ (hn h).elim⟩
  · replace hd := hd.trans (show fieldDisc m = 4*(m:ℤ) by simp [fieldDisc,h])
    have hnat : (2*γ.a.natAbs)^2+γ.b.natAbs^2 = 4*m := by exact_mod_cast hd
    have hb₂ : γ.b.natAbs%2 = 0 := by
      have hmod := congrArg (·%4) hnat
      rw [Nat.add_mod,square_residue_four,square_residue_four] at hmod
      simp at hmod
      split_ifs at hmod
      omega
    have hb : γ.b.natAbs = 2*(γ.b.natAbs/2) := by omega
    simp only [if_neg h]
    exact ⟨by nlinarith only [hnat,congrArg (·^2) hb],fun _ ↦ hb₂⟩

private lemma card_typeA_eq_card_APairs {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeA γ} = Nat.card (APairs m) := by
  let f : {γ : Reduced (fieldDisc m) // IsTypeA γ} → APairs m := fun ⟨γ,hA⟩ ↦
    ⟨⟨(if m%4 = 1 then 2*γ.a.natAbs else γ.a.natAbs,
      if m%4 = 1 then γ.b.natAbs else γ.b.natAbs/2),(A_pair_coordinates γ hA).1⟩,
      fun h ↦ by simp [h]⟩
  have neg_b (γ : Reduced (fieldDisc m)) : γ.b < 0 := by
    exact_mod_cast (show (γ.b:ℝ)<0 by linarith [γ.reduced_mid,γ.reduced_upper])
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨γ,hγ⟩ ⟨δ,hδ⟩ he
    have h₁ := congrArg (fun p : APairs m ↦ p.1.1.1) he
    have h₂ := congrArg (fun p : APairs m ↦ p.1.1.2) he
    dsimp [f] at h₁ h₂
    have ha := γ.a_pos
    have ha' := δ.a_pos
    have hb := neg_b γ
    have hb' := neg_b δ
    have par := (A_pair_coordinates γ hγ).2
    have par' := (A_pair_coordinates δ hδ).2
    have aa : γ.a = δ.a := by
      split_ifs at h₁ <;> omega
    have bb : γ.b = δ.b := by
      split_ifs at h₂ <;> omega
    have cc : γ.c = δ.c := by rw [(isTypeA_iff _).mp hγ,(isTypeA_iff _).mp hδ,aa]
    apply Subtype.ext
    cases γ; cases δ; congr
  · rintro p
    obtain ⟨⟨⟨x,y⟩,hxy⟩,hp⟩ := p
    change x^2+y^2 = m at hxy
    change (m%4 = 1 → x%2 = 0) at hp
    have pos := pair_pos hm hsf (⟨(x,y),hxy⟩ : Pairs m)
    change 0 < x ∧ 0 < y at pos
    have hc := pair_coprime hsf (⟨(x,y),hxy⟩ : Pairs m)
    change x.Coprime y at hc
    by_cases hm₁ : m%4 = 1
    · have hx := hp hm₁
      have hd : fieldDisc m = (2*((x/2:ℕ):ℤ))^2+(y:ℤ)^2 := by
        rw [fieldDisc,if_pos hm₁]
        exact_mod_cast (show m=(2*(x/2))^2+y^2 by
          have hx' : 2*(x/2) = x := by omega
          rw [hx',hxy])
      obtain ⟨γ,hA,ha,hb⟩ := exists_typeA_with_coefficients (a:=x/2) (b:=y) (by omega) pos.2
        (hc.of_dvd_left (show x/2 ∣ x from ⟨2,by omega⟩)) hd
      refine ⟨⟨γ,hA⟩,Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
      · simp [f,hm₁,ha]; omega
      · simp [f,hm₁,hb]
    · have hmod := congrArg (·%4) hxy
      rw [Nat.add_mod,square_residue_four,square_residue_four] at hmod
      have hxo : Odd x := by
        rw [Nat.odd_iff]
        by_contra! hn
        have hx : x%2 = 0 := by omega
        have hy : y%2 = 0 := by split_ifs at hmod <;> omega
        have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
        rw [hc.gcd_eq_one] at hd
        omega
      have hd : fieldDisc m=(2*(x:ℤ))^2+((2*y:ℕ):ℤ)^2 := by
        rw [fieldDisc,if_neg hm₁,←hxy]; push_cast; ring
      obtain ⟨γ,hA,ha,hb⟩ := exists_typeA_with_coefficients pos.1 (show 0 < 2*y by omega)
        (hxo.coprime_two_right.mul_right hc) hd
      refine ⟨⟨γ,hA⟩,Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩ <;> simp [f,hm₁,ha,hb,Int.natAbs_mul]

private def swapPair {m : ℕ} (p : Pairs m) : Pairs m :=
  ⟨(p.1.2,p.1.1),by simpa only [add_comm] using p.2⟩

private lemma card_APairs_double {m : ℕ} (h : m % 4 = 1) :
    Nat.card (APairs m) * 2 = Nat.card (Pairs m) := by
  have parity (p : Pairs m) : p.1.1%2 = 0 ↔ p.1.2%2 ≠ 0 := by
    have he := congrArg (·%4) p.prop
    rw [Nat.add_mod,square_residue_four,square_residue_four,h] at he
    split_ifs at he <;> omega
  let f : APairs m × Bool → Pairs m := fun ⟨p,b⟩ ↦ if b then swapPair p.1 else p.1
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p,a⟩ ⟨q,b⟩ he
      have hp := p.2 h
      have hq := q.2 h
      have hp' := (parity p.1).mp hp
      have hq' := (parity q.1).mp hq
      cases a <;> cases b
      · exact Prod.ext (Subtype.ext he) rfl
      · exact False.elim (hq' (by simpa [f,swapPair] using (congrArg (fun t : Pairs m ↦ t.1.1%2) he).symm.trans hp))
      · exact False.elim (hp' (by simpa [f,swapPair] using (congrArg (fun t : Pairs m ↦ t.1.1%2) he).trans hq))
      · exact Prod.ext (Subtype.ext (congrArg swapPair he)) rfl
    · intro p
      by_cases hp : p.1.1%2 = 0
      · exact ⟨(⟨p,fun _ ↦ hp⟩,false),rfl⟩
      · exact ⟨(⟨swapPair p,fun _ ↦ by change p.1.2%2 = 0; by_contra hn; exact hp ((parity p).mpr hn)⟩,true),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod]
  norm_num

private lemma card_APairs_of_mod_ne_one {m : ℕ} (h : m % 4 ≠ 1) :
    Nat.card (APairs m) = Nat.card (Pairs m) := by
  apply Nat.card_congr (Equiv.ofBijective Subtype.val ?_)
  exact ⟨Subtype.val_injective,fun p ↦ ⟨⟨p,fun he ↦ (h he).elim⟩,rfl⟩⟩

theorem card_typeA (m : ℕ) (hm : 1 < m) (hsf : Squarefree m)
    (hsum : ∃ a b : ℕ, m = a ^ 2 + b ^ 2) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeA γ} = 2 ^ (m.primeFactors.card - 1) := by
  rw [card_typeA_eq_card_APairs hm hsf]
  have he := (card_pairs_eq_E hm hsf).trans (E_eq_pow_card_odd_primeFactors hsf hsum)
  by_cases hm₁ : m%4 = 1
  · have ht : 2 ∉ m.primeFactors := fun h ↦ by have := Nat.dvd_of_mem_primeFactors h; omega
    rw [Finset.erase_eq_of_notMem ht] at he
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hpos : 0 < m.primeFactors.card := Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,hsf.ne_zero⟩⟩
    have hc := (card_APairs_double hm₁).trans he
    nth_rw 1 [show m.primeFactors.card = (m.primeFactors.card - 1)+1 by omega] at hc
    rw [pow_succ] at hc; omega
  · rw [card_APairs_of_mod_ne_one hm₁,he]
    obtain ⟨x,y,hxy⟩ := hsum
    have hd := congrArg (·%4) hxy
    rw [Nat.add_mod,square_residue_four,square_residue_four] at hd
    have hd₂ : 2 ∣ m := by split_ifs at hd <;> omega
    rw [Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd₂,hsf.ne_zero⟩)]

end RealQuadratic
