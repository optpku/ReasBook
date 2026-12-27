/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Proposition 4.63 · Keune, *Number Fields* -/

@[expose] public section

private theorem undo_digit (k : ℤ) {z : ℝ} (hz : 1 < z) :
    Real.gaussMap ((k:ℝ)+z⁻¹)=z := by
  have hz0 := zero_lt_one.trans hz
  have hf : ⌊(k:ℝ)+z⁻¹⌋=k := Int.floor_eq_iff.mpr
    ⟨by linarith [inv_pos.mpr hz0], by linarith [(inv_lt_one₀ hz0).mpr hz]⟩
  rw [Real.gaussMap_eq_inv_sub_floor,hf,add_sub_cancel_left,inv_inv]

private theorem undo_matrix (x : ℝ) (hx : 1 < x) (p q r s : ℤ)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) (hs : 0 < s) (hsq : s < q) :
    ∃ n : ℕ, 0 < n ∧ (Real.gaussMap^[n]) (((p:ℝ)*x+r)/((q:ℝ)*x+s))=x := by
  -- Removing the next integer digit is Euclidean division of the first column.
  let k := p/q
  let u := p%q
  let v := r-k*s
  have hq : 0 < q := hs.trans hsq
  have hu0 : 0 ≤ u := Int.emod_nonneg _ hq.ne'
  have huq : u < q := Int.emod_lt_of_pos _ hq
  have hp : p = u+k*q := (Int.emod_add_ediv_mul p q).symm
  have hr : r = v+k*s := by dsimp [v]; ring
  have hd : u*s-q*v = 1 ∨ u*s-q*v= -1 := by
    rcases hdet with h|h
    · left; calc u*s-q*v = p*s-q*r := by rw [hp,hr]; ring
                 _ = 1 := h
    · right; calc u*s-q*v = p*s-q*r := by rw [hp,hr]; ring
                  _ = -1 := h
  have hu : 0 < u := by
    by_contra h
    have h0 : u = 0 := by omega
    have hdv : q ∣ 1 := by
      rcases hd with h|h <;> rw [h0,zero_mul,zero_sub] at h
      · exact ⟨-v, by rw [mul_neg]; linarith⟩
      · exact ⟨v,by linarith⟩
    have hq1 := Int.le_of_dvd (by decide : (0:ℤ)<1) hdv
    omega
  have hv : 0 ≤ v := by
    by_contra hv
    have hb := mul_nonneg (show 0 ≤ q by omega) (show 0≤-v-1 by omega)
    have hb' := mul_pos hu hs
    rcases hd with h|h <;> nlinarith
  have hvu : v ≤ u := by
    by_contra hv'
    have e := mul_nonneg (show 0 ≤ v-u-1 by omega) hq.le
    have f := mul_nonneg hu.le (sub_nonneg.mpr hsq.le)
    rcases hd with h|h <;> nlinarith
  have hvs : v ≤ s := by
    by_contra hv'
    have e := mul_nonneg (show 0 ≤ v-s-1 by omega) hq.le
    have f := mul_nonneg hs.le (sub_nonneg.mpr huq.le)
    rcases hd with h|h <;> nlinarith
  let z : ℝ := ((q:ℝ)*x+s)/((u:ℝ)*x+v)
  have hx0 := zero_lt_one.trans hx
  have hux : 0<(u:ℝ)*x+v := add_pos_of_pos_of_nonneg
    (mul_pos (by exact_mod_cast hu) hx0) (by exact_mod_cast hv)
  have hqx : 0<(q:ℝ)*x+s := add_pos (mul_pos (by exact_mod_cast hq) hx0) (by exact_mod_cast hs)
  have hz : 1 < z := by
    apply (lt_div_iff₀ hux).mpr
    have huq' : (u:ℝ)<q := by exact_mod_cast huq
    have hs' : (v:ℝ)≤s := by exact_mod_cast hvs
    nlinarith [mul_pos (sub_pos.mpr huq') (zero_lt_one.trans hx)]
  have he : ((p:ℝ)*x+r)/((q:ℝ)*x+s)=(k:ℝ)+z⁻¹ := by
    have H : (p:ℝ) = u+(k:ℝ)*q := by exact_mod_cast hp
    have H' : (r:ℝ) = v+(k:ℝ)*s := by exact_mod_cast hr
    rw [H,H']; dsimp [z]; rw [inv_div]; field_simp; ring
  -- The two endpoint cases give one or two final steps. Otherwise the new
  -- denominator coefficient is the positive remainder, strictly smaller than q.
  have next : ∃ n : ℕ, 0 < n ∧ (Real.gaussMap^[n]) z = x := by
    by_cases hv0 : v = 0
    · have h : u*s = 1 := by rcases hd with h|h <;> rw [hv0,mul_zero,sub_zero] at h <;> nlinarith [mul_pos hu hs]
      have hu1 : u = 1 := by nlinarith [mul_nonneg hu.le (show 0 ≤ s-1 by omega)]
      have hs1 : s = 1 := by simpa [hu1] using h
      refine ⟨1, by decide, ?_⟩
      change Real.gaussMap z = x
      have hx0 := zero_lt_one.trans hx
      have hh : z=(q:ℝ)+x⁻¹ := by dsimp [z]; rw [hu1,hs1,hv0]; push_cast; field_simp; ring
      rw [hh,undo_digit q hx]
    · by_cases huv : v = u
      · have h : u*(q-s)=1 := by
          rw [huv] at hd
          rcases hd with h|h <;> nlinarith [mul_pos hu (sub_pos.mpr hsq)]
        have hu1 : u = 1 := by nlinarith [mul_nonneg hu.le (show 0 ≤ q-s-1 by omega)]
        have hqs : q = s+1 := by rw [hu1,one_mul] at h; omega
        refine ⟨2,by decide,?_⟩
        have ht : 1<(1:ℤ)+(x:ℝ)⁻¹ := by norm_num; positivity
        have hh : z=(s:ℝ)+((1:ℤ)+(x:ℝ)⁻¹)⁻¹ := by
          dsimp [z]; rw [huv,hu1,hqs]; push_cast
          field_simp (disch := positivity)
          ring
        change Real.gaussMap (Real.gaussMap z)=x
        rw [hh,undo_digit s ht,undo_digit (1:ℤ) hx]
      · apply undo_matrix x hx q u s v
        · rcases hd with h|h
          · right; linarith
          · left; linarith
        · omega
        · omega
  obtain ⟨n,hn,h⟩ := next
  refine ⟨n+1,by omega,?_⟩
  rw [Function.iterate_succ_apply,he,undo_digit k hz]; exact h
termination_by q.toNat
decreasing_by omega

theorem Real.exists_gaussMap_iterate_mobius_eq
    (x : ℝ) (hx : Irrational x) (hx1 : 1 < x) (p q r s : ℤ)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1)
    (hs : 0 < s) (hsq : s < q) :
    ∃ n : ℕ, 0 < n ∧
      (Real.gaussMap^[n]) (((p : ℝ) * x + r) / ((q : ℝ) * x + s)) = x := by
  exact undo_matrix x hx1 p q r s hdet hs hsq
