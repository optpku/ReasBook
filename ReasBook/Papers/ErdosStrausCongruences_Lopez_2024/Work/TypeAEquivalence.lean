/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.AdditionalProofs
import Mathlib.Data.Nat.Prime.Basic

namespace ESExperiment

/-- Positivity makes the denominator product too large for p to divide d. -/
theorem typeA_prime_not_dvd_multiplier {p d u v : Nat} (hp : 0 < p)
    (h : TypeAWith p d u v) : ¬ p ∣ d := by
  obtain ⟨hd, hu, hv, he⟩ := h
  rintro ⟨D, hD⟩
  have hDp : 0 < D := by
    by_contra hn
    have : D = 0 := by omega
    rw [this, Nat.mul_zero] at hD
    omega
  have heq : p * (4 * (D * (u * v))) = p * (1 + u + v) := by
    calc
      p * (4 * (D * (u * v))) = 4 * ((p*D) * (u*v)) := by ring
      _ = p * (1 + u + v) := by rw [← hD]; exact he
  have hcancel := Nat.eq_of_mul_eq_mul_left hp heq
  have hsum := positive_sum_le_mul_add_one hu hv
  have hprod : 0 < u*v := Nat.mul_pos hu hv
  have hmin := Nat.mul_le_mul_right (u*v) (show 4 ≤ 4*D by omega)
  have heq' : (4*D)*(u*v)=1+u+v := by simpa [Nat.mul_assoc] using hcancel
  omega

/-- The source's prime hypothesis forces p to divide u or v. -/
theorem typeA_prime_divides_parameter {p d u v : Nat} (hp : Nat.Prime p)
    (h4 : ¬ p ∣ 4) (h : TypeAWith p d u v) : p ∣ u ∨ p ∣ v := by
  have hnd := typeA_prime_not_dvd_multiplier hp.pos h
  have hprod : p ∣ 4 * (d * (u*v)) := by
    rw [h.2.2.2]
    exact Nat.dvd_mul_right _ _
  have hduv : p ∣ d * (u*v) := (hp.dvd_mul.mp hprod).resolve_left h4
  exact hp.dvd_mul.mp ((hp.dvd_mul.mp hduv).resolve_left hnd)

/-- Recover the original divisor criterion from an oriented Type A witness. -/
theorem typeA_multiple_v_divisor_parameters {k d u v : Nat}
    (h : TypeAWith (4 * k + 1) d u v) (hdiv : (4 * k + 1) ∣ v) :
    ∃ t : Nat, d*u=k+1+t ∧ (3+4*t) ∣ u+1 := by
  obtain ⟨hd, hu, hv, he⟩ := h
  obtain ⟨n, hn⟩ := hdiv
  have hnp : 0 < n := by
    by_contra hzero
    have : n=0 := by omega
    rw [this, Nat.mul_zero] at hn
    omega
  have heq : (4*k+1) * ((4*d*u)*n) = (4*k+1) * (1+u+(4*k+1)*n) := by
    calc
      (4*k+1) * ((4*d*u)*n) = 4*(d*(u*((4*k+1)*n))) := by ring
      _ = (4*k+1)*(1+u+(4*k+1)*n) := by rw [← hn]; exact he
  have hec : (4*d*u)*n = 1+u+(4*k+1)*n :=
    Nat.eq_of_mul_eq_mul_left (by omega) heq
  have hlt : 4*k+1 < 4*d*u := Nat.lt_of_mul_lt_mul_right (by omega :
    (4*k+1)*n < (4*d*u)*n)
  let T := 4*d*u-(4*k+1)
  have hTp : 0 < T := by dsimp [T]; omega
  have hT : T+(4*k+1)=4*d*u := by dsimp [T]; omega
  have hTn : T*n = u+1 := by
    have hx : (T+(4*k+1))*n = (4*d*u)*n := by rw [hT]
    rw [Nat.add_mul, hec] at hx
    omega
  have hT' : T+(4*k+1)=4*(d*u) := by simpa [Nat.mul_assoc] using hT
  have hmod : T % 4 = 3 := by omega
  let t := T/4
  have ht : T = 3+4*t := by dsimp [t]; omega
  have hdw : d*u = k+1+t := by omega
  refine ⟨t,hdw,⟨n,?_⟩⟩
  rw [← ht]
  omega

theorem ACriterion_of_typeA_multiple_v {k d u v : Nat}
    (h : TypeAWith (4 * k + 1) d u v) (hdiv : (4 * k + 1) ∣ v) : ACriterion k := by
  obtain ⟨t,hdw,hres⟩ := typeA_multiple_v_divisor_parameters h hdiv
  exact ⟨t,u,h.2.1,⟨d,by simpa [Nat.mul_comm] using hdw.symm⟩,hres⟩

/-- The complete Type A divisor equivalence for primes of the paper's form.
The forward argument is reconstructed here, rather than postulated as an axiom. -/
theorem hasTypeA_iff_ACriterion_prime (k : Nat) (hp : Nat.Prime (4 * k + 1)) :
    HasTypeA (4*k+1) ↔ ACriterion k := by
  constructor
  · rintro ⟨d,u,v,h⟩
    have hp5 : 5 ≤ 4*k+1 := by have := hp.two_le; omega
    have h4 : ¬ (4*k+1) ∣ 4 := by
      intro hdvd
      have := Nat.le_of_dvd (by decide : 0 < (4:Nat)) hdvd
      omega
    rcases typeA_prime_divides_parameter hp h4 h with hdu | hdv
    · apply ACriterion_of_typeA_multiple_v (d:=d) (u:=v) (v:=u) _ hdu
      obtain ⟨hd,hu,hv,he⟩ := h
      refine ⟨hd,hv,hu,?_⟩
      simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    · exact ACriterion_of_typeA_multiple_v h hdv
  · exact hasTypeA_of_ACriterion

/-- The t=0 special case printed immediately after Theorem 1. -/
theorem hasTypeA_of_two_mod_three_divisor {k w : Nat} (hw : 0 < w)
    (hdiv : w ∣ k + 1) (hmod : w % 3 = 2) : HasTypeA (4 * k + 1) := by
  apply hasTypeA_of_ACriterion
  refine ⟨0,w,hw,by simpa using hdiv,?_⟩
  change 3 ∣ w+1
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- The composite example genuinely separates Type A existence from the
prime-only criterion. This records the boundary rather than changing it. -/
theorem not_ACriterion_six : ¬ ACriterion 6 := by
  rintro ⟨t,w,hw,hdiv,hres⟩
  have htb := typeA_t_bound hw hdiv hres
  have ht : t=0 ∨ t=1 := by omega
  rcases ht with rfl | rfl
  · have hd7 : w ∣ 7 := by simpa using hdiv
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd7 with hw1 | hw7
    · subst w; norm_num at hres
    · subst w; norm_num at hres
  · have hw8 : w ≤ 8 := Nat.le_of_dvd (by decide) hdiv
    obtain ⟨c,hc⟩ := hres
    have hw6 : w=6 := by omega
    subst w
    norm_num at hdiv

theorem composite_typeA_criterion_counterexample : HasTypeA (4*6+1) ∧ ¬ ACriterion 6 :=
  ⟨hasTypeA_twentyFive,not_ACriterion_six⟩

/-- Proposition 1's multiplier estimate for every Type A representation, with
prime parameter recovery supplied rather than assumed. -/
theorem typeA_multiplier_bound_prime {k d u v : Nat} (hp : Nat.Prime (4 * k + 1))
    (h : TypeAWith (4 * k + 1) d u v) : d ≤ ((4 * k + 1) + 3) / 8 := by
  have hp5 : 5 ≤ 4*k+1 := by have := hp.two_le; omega
  have h4 : ¬ (4*k+1) ∣ 4 := by
    intro hdvd
    have := Nat.le_of_dvd (by decide : 0 < (4:Nat)) hdvd
    omega
  rcases typeA_prime_divides_parameter hp h4 h with hdu | hdv
  · have hs : TypeAWith (4*k+1) d v u := by
      obtain ⟨hd,hu,hv,he⟩ := h
      refine ⟨hd,hv,hu,?_⟩
      simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    obtain ⟨t,heq,hres⟩ := typeA_multiple_v_divisor_parameters hs hdu
    have hb := typeA_construction_multiplier_linear_bound hs.2.1 hs.1 hres heq
    omega
  · obtain ⟨t,heq,hres⟩ := typeA_multiple_v_divisor_parameters h hdv
    have hb := typeA_construction_multiplier_linear_bound h.2.1 h.1 hres heq
    omega

theorem typeA_multiplier_bound_attained_thirteen :
    TypeAWith 13 2 2 13 ∧ 2=(13+3)/8 := by norm_num [TypeAWith]

/-- Recover the original Type A congruence from an oriented witness. -/
theorem typeA_congruence_of_multiple_v {p d u v : Nat} (hp : 0 < p)
    (h : TypeAWith p d u v) (hdiv : p ∣ v) :
    ∃ n : Nat, 0 < n ∧ (4*d*n-1) ∣ p+4*d := by
  obtain ⟨hd,hu,hv,he⟩ := h
  obtain ⟨n,hn⟩ := hdiv
  have hnp : 0 < n := by
    by_contra hzero
    have : n=0 := by omega
    rw [this,Nat.mul_zero] at hn
    omega
  have heq : p*((4*d*u)*n) = p*(1+u+p*n) := by
    calc
      p*((4*d*u)*n) = 4*(d*(u*(p*n))) := by ring
      _ = p*(1+u+p*n) := by rw [← hn]; exact he
  have hec : (4*d*u)*n=1+u+p*n := Nat.eq_of_mul_eq_mul_left hp heq
  have hlt : p<4*d*u := Nat.lt_of_mul_lt_mul_right (by omega : p*n<(4*d*u)*n)
  let T := 4*d*u-p
  have hT : T+p=4*d*u := by dsimp [T]; omega
  have hTn : T*n=u+1 := by
    have hx : (T+p)*n=(4*d*u)*n := by rw [hT]
    rw [Nat.add_mul,hec] at hx
    omega
  have hfour : 4 ≤ 4*d*n := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 (Nat.mul_pos hd hnp)
  have hM : (4*d*n-1)+1=4*d*n := by omega
  have hidentity : (4*d*n-1)*T+T=(p+4*d)+T := by
    calc
      (4*d*n-1)*T+T = ((4*d*n-1)+1)*T := by ring
      _ = (4*d*n)*T := by rw [hM]
      _ = 4*d*(T*n) := by ring
      _ = 4*d*(u+1) := by rw [hTn]
      _ = 4*d*u+4*d := by ring
      _ = (p+4*d)+T := by omega
  refine ⟨n,hnp,T,?_⟩
  exact (Nat.add_right_cancel hidentity).symm

/-- Theorem 7's existence equivalence, including the exceptional prime 2. -/
theorem hasTypeA_iff_exists_congruence_prime (p : Nat) (hp : Nat.Prime p) :
    HasTypeA p ↔ ∃ d : Nat, 0 < d ∧ ∃ n : Nat,
      0 < n ∧ (4*d*n-1) ∣ p+4*d := by
  constructor
  · intro hA
    by_cases hp2 : p=2
    · subst p
      exact ⟨1,by decide,1,by decide,by decide⟩
    have h4 : ¬ p ∣ 4 := by
      intro hpd
      have hptwo : p ∣ 2 := by
        have hx : p ∣ 2*2 := hpd
        rcases hp.dvd_mul.mp hx with h | h <;> exact h
      have hle := Nat.le_of_dvd (by decide : 0 < (2:Nat)) hptwo
      have hlo := hp.two_le
      have : p=2 := by omega
      exact hp2 this
    obtain ⟨d,u,v,h⟩ := hA
    refine ⟨d,h.1,?_⟩
    rcases typeA_prime_divides_parameter hp h4 h with hdu | hdv
    · have hs : TypeAWith p d v u := by
        obtain ⟨hd,hu,hv,he⟩ := h
        refine ⟨hd,hv,hu,?_⟩
        simpa [Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using he
      exact typeA_congruence_of_multiple_v hp.pos hs hdu
    · exact typeA_congruence_of_multiple_v hp.pos h hdv
  · rintro ⟨d,hd,n,hn,hc⟩
    obtain ⟨u,v,hu,hv,he⟩ := typeA_cleared_of_congruence hp.pos hd hn hc
    exact ⟨d,u,v,hd,hu,hv,he⟩

theorem typeA_multiplier_bound_prime_modFour {p d u v : Nat} (hp : Nat.Prime p)
    (hmod : p % 4 = 1) (h : TypeAWith p d u v) : d ≤ (p+3)/8 := by
  have he : p=4*(p/4)+1 := by omega
  have hb := typeA_multiplier_bound_prime (k:=p/4)
    (show Nat.Prime (4*(p/4)+1) by rw [← he]; exact hp)
    (show TypeAWith (4*(p/4)+1) d u v by rw [← he]; exact h)
  rwa [← he] at hb

end ESExperiment
