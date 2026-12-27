/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Gauss

@[expose] public noncomputable section
namespace NFQuad
open NumberField IsCyclotomicExtension
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
lemma even_dvd (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (he : Even n) (k : ℕ) (z : L)
    (hz : IsPrimitiveRoot z k) (hk : 0 < k) : k ∣ n := by
  letI : NeZero k := ⟨hk.ne'⟩
  have h := hz.lcm_totient_le_finrank (zeta_spec n ℚ L)
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hk (NeZero.pos n)))
  rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))] at h
  have hd := Nat.lcm_dvd (hz.dvd_of_isCyclotomicExtension n hk.ne') (dvd_mul_left n 2)
  obtain ⟨a,ha⟩ := Nat.dvd_lcm_right k n
  rw [ha,mul_comm 2 n] at hd
  rcases (Nat.dvd_prime Nat.prime_two).mp ((Nat.mul_dvd_mul_iff_left (NeZero.pos n)).mp hd) with h1|h2
  · simpa only [ha,h1,mul_one] using (Nat.dvd_lcm_left k n)
  · rw [ha,h2,mul_comm n 2,Nat.totient_two_mul_of_even he] at h
    have := Nat.totient_pos.mpr (NeZero.pos n)
    omega

set_option maxHeartbeats 1500000 in
lemma prim_two (k : ℕ) (L : Type*) [Field L] [NumberField L] (z : L)
    (h : z ^ (2 ^ k) = -1) : IsPrimitiveRoot z (2 ^ (k + 1)) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow
  · rw [h]; norm_num
  · rw [pow_succ,pow_mul,h]; norm_num

set_option maxHeartbeats 1500000 in
lemma minus_level (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] :
    (∃ x : L, x^2 = -1) ↔ 4 ∣ n := by
  constructor
  · rintro ⟨x,h⟩
    have hx : IsPrimitiveRoot x 4 := prim_two 1 L x h
    have hd := hx.dvd_of_isCyclotomicExtension n (by decide)
    exact even_dvd n L (even_iff_two_dvd.mpr (by omega)) 4 x hx (by decide)
  · intro hd
    obtain ⟨x,hx⟩ := get_root n L 4 (by decide) hd
    exact ⟨x,(show IsPrimitiveRoot (x^2) 2 from hx.pow_of_dvd (p:=2) (by decide) (by decide)).eq_neg_one_of_two_right⟩

set_option maxHeartbeats 1500000 in
lemma eighth (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (x : L) (h : x ^ 2 = 2 ∨ x ^ 2 = -2)
    (h4 : 4 ∣ n) : 8 ∣ n := by
  obtain ⟨i,hi⟩ := (minus_level n L).mpr h4
  let u := x*(1+i)/2
  have hu : u^4 = -1 := by
    have hz : u^2 = i ∨ u^2 = -i := by
      unfold u
      rw [div_pow,mul_pow,add_sq,hi]
      rcases h with h|h
      · left; rw [h];ring
      · right;rw [h];ring
    rw [show 4 = 2*2 by rfl,pow_mul]
    rcases hz with h|h <;> rw [h] <;> simp [hi]
  exact even_dvd n L (even_iff_two_dvd.mpr (by omega)) 8 u (prim_two 2 L u hu) (by decide)

set_option maxHeartbeats 1500000 in
lemma eight_level (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (x : L) (h : x ^ 2 = 2 ∨ x ^ 2 = -2)
    (he : 2 ∣ n) : 8 ∣ n := by
  let E := CyclotomicField (2*n) ℚ
  letI : IsCyclotomicExtension {2*n} ℚ E := CyclotomicField.isCyclotomicExtension _ _
  obtain ⟨z,hz⟩ := get_root (2*n) E n (NeZero.pos n) (dvd_mul_left _ _)
  let F := IntermediateField.adjoin ℚ ({z} : Set E)
  letI : IsCyclotomicExtension {n} ℚ F :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ E F hz).mpr rfl
  let f := F.val.comp (IsCyclotomicExtension.algEquiv {n} ℚ L F).toAlgHom
  have h' : (f x)^2 = 2 ∨ (f x)^2 = -2 := by
    have h2 : f 2 = 2 := by simpa only [Nat.cast_ofNat] using map_natCast f 2
    rw [← map_pow]; rcases h with hx|hx <;> simp [hx,h2]
  have hd := eighth (2*n) E (f x) h' (by omega)
  exact eighth n L x h (by omega)
end NFQuad
