/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Residue
public import NumberFields_Keune_2023.Ch9.Theorem_9_141

@[expose] public noncomputable section
namespace NFQuarter
open NumberField
open scoped NumberField Pointwise
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]

set_option maxHeartbeats 1500000 in
lemma split_one {p : ℕ} [hp : Fact p.Prime] (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 ≠ 1) :
    (ratp p).inertiaDegIn (𝓞 K) = 1 ↔ IsSquare (m : ZMod p) := by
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
lemma ram_one {p : ℕ} [hp : Fact p.Prime] (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 ≠ 1) :
    (ratp p).ramificationIdxIn (𝓞 K) = 1 ↔ ¬(p:ℤ) ∣ 4*m := by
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

lemma count_two (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    {p : ℕ} [hp : Fact p.Prime] :
    ((ratp p).primesOver (𝓞 K)).ncard *
      ((ratp p).ramificationIdxIn (𝓞 K) * (ratp p).inertiaDegIn (𝓞 K)) = 2 := by
  haveI := ratp_max hp.out
  rw [Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (ratp p) (𝓞 K) Gal(K/ℚ),
    IsGalois.card_aut_eq_finrank,Algebra.IsQuadraticExtension.finrank_eq_two ℚ K]

set_option maxHeartbeats 1500000 in
lemma prime_val {p N : ℕ} [hp : Fact p.Prime] [NeZero N] (hn : N = (4 * m).natAbs)
    (hm : m < 0) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (hd : ¬ (p:ℤ) ∣ 4*m) : χ p = (quadraticChar (ZMod p) (m:ZMod p) : ℂ) := by
  have hp' : p ≠ 2 := by intro h;apply hd;rw [h];exact dvd_mul_of_dvd_left (by norm_num) _
  have hop := hp.out.odd_of_ne_two hp'
  have en : (N:ℤ) = -(4*m) := by omega
  rw [hg.2 p hop,en,jacobiSym.neg _ hop,jacobiSym.mul_left,jacobiSym.at_four hop,
    one_mul,← jacobiSym.legendreSym.to_jacobiSym,legendreSym,ho,Int.cast_mul]
  split
  · rename_i h
    rw [ZMod.χ₄_nat_one_mod_four h];simp
  · rw [Nat.odd_iff] at hop
    rw [ZMod.χ₄_nat_three_mod_four (show p%4 = 3 by omega)]; simp
end NFQuarter
