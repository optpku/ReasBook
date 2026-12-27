/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_161_Residue
public import NumberFields_Keune_2023.Ch9.Theorem_9_141

@[expose] public noncomputable section
namespace NFHalf
open NFQuarter
open NumberField
open scoped NumberField Pointwise
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]

set_option maxHeartbeats 1500000 in
lemma split_one {p : ℕ} [hp : Fact p.Prime] (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) :
    (ratp p).inertiaDegIn (𝓞 K) = 1 ↔ root m p := by
  haveI := ratp_max hp.out
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (ratp p)
  haveI : Q.IsMaximal := hQ
  haveI : Q.LiesOver (ratp p) := hq
  have hv : Ideal.absNorm Q = p ^ ((ratp p).inertiaDegIn (𝓞 K)) := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg (p := ratp p) (P := Q) (G := Gal(K/ℚ)),
      ← Ideal.absNorm_pow_inertiaDeg (ratp p) Q]
    simp [ratp,Ideal.absNorm_span_singleton]
  rw [← residue_iff m x hx h Q,hv]
  exact ⟨fun ht => by rw [ht,pow_one],fun ht => Nat.pow_right_injective hp.out.one_lt
    (ht.trans (pow_one p).symm)⟩

set_option maxHeartbeats 1500000 in
lemma ram_one {p : ℕ} [hp : Fact p.Prime] (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) :
    (ratp p).ramificationIdxIn (𝓞 K) = 1 ↔ ¬(p:ℤ) ∣ m := by
  haveI := ratp_max hp.out
  rw [← field_discr m x hx h,NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp.out),Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · intro e Q hQ hq
    haveI : Q.LiesOver (ratp p) := hq
    rwa [← Ideal.ramificationIdxIn_eq_ramificationIdx (p := ratp p) (P := Q) (G := Gal(K/ℚ))]
  · intro hu
    obtain ⟨Q,hQ,hq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (ratp p)
    haveI : Q.IsMaximal := hQ
    haveI : Q.LiesOver (ratp p) := hq
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (p := ratp p) (P := Q) (G := Gal(K/ℚ))]
    exact hu Q hq

set_option maxHeartbeats 1500000 in
lemma root_odd {p : ℕ} [hp : Fact p.Prime] (hp' : p ≠ 2) (h : m % 4 = 1) :
    root m p ↔ IsSquare (m : ZMod p) := by
  have he : (4:ZMod p)*↑((m-1)/4:ℤ) = (m:ZMod p) - 1 := by
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_one] using congrArg (fun k : ℤ => (k:ZMod p)) (show 4*((m-1)/4) = m - 1 by omega)
  have hn : (2:ZMod p) ≠ 0 := by
    have hh : (2:ℕ) < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp')
    have h2 : (↑(2:ℕ):ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) hh
    simpa using h2
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨2*a-1,?_⟩
    linear_combination -4*ha-he
  · rintro ⟨b,hb⟩
    refine ⟨(b+1)/2,?_⟩
    field_simp
    linear_combination -hb - he

set_option maxHeartbeats 1500000 in
lemma root_two (h : m % 4 = 1) : root m 2 ↔ m % 8 = 1 := by
  have hs : ∀ a : ZMod 2, a^2 = a := by decide
  simp only [root,hs]
  have hh : (↑((m-1)/4:ℤ) : ZMod 2) = 0 ↔ m % 8 = 1 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd];norm_num;omega
  constructor
  · rintro ⟨a,ha⟩
    exact hh.mp (add_left_cancel (ha.symm.trans (add_zero a).symm))
  · exact fun e => ⟨0,by rw [hh.mpr e,add_zero]⟩

set_option maxHeartbeats 1500000 in
lemma two_val {N : ℕ} [NeZero N] (hn : N = m.natAbs)
    (hm : m < 0) (h : m % 4 = 1) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) :
    χ 2 = if m%8 = 1 then 1 else -1 := by
  have ho : Odd (N+2) := by rw [Nat.odd_iff];omega
  have e : (↑(N+2:ℕ) : ZMod N) = 2 := by simp
  have ej : jacobiSym N (N+2) = jacobiSym (-2) (N+2) := by
    apply jacobiSym.mod_left'
    push_cast
    conv_lhs => lhs; rw [show (N:ℤ) = -2 + (N+2:ℤ) by ring]
    rw [Int.add_emod_right]
  rw [← e,hg.2 _ ho,if_pos (show (N+2)%4 = 1 by omega),mul_one,ej,
    jacobiSym.at_neg_two ho,ZMod.χ₈'_nat_eq_if_mod_eight]
  split_ifs <;> try omega
  all_goals norm_num

set_option maxHeartbeats 1500000 in
lemma prime_val {p N : ℕ} [hp : Fact p.Prime] [NeZero N] (hn : N = m.natAbs)
    (hm : m < 0) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (hp' : p ≠ 2) : χ p = (quadraticChar (ZMod p) (m:ZMod p) : ℂ) := by
  have hop := hp.out.odd_of_ne_two hp'
  have en : (N:ℤ) = -m := by omega
  rw [hg.2 p hop,en,jacobiSym.neg _ hop,← jacobiSym.legendreSym.to_jacobiSym,legendreSym,ho,Int.cast_mul]
  split
  · rename_i h
    rw [ZMod.χ₄_nat_one_mod_four h];simp
  · rw [Nat.odd_iff] at hop
    rw [ZMod.χ₄_nat_three_mod_four (show p%4 = 3 by omega)]; simp
end NFHalf
