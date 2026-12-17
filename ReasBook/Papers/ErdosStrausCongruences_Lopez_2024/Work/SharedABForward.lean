/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements
import ErdosStrausCongruences_Lopez_2024.Work.PrimeClassification

namespace ESExperiment

/-- The two Type B parameters are coprime for prime input. -/
theorem prime_typeB_parameters_coprime {p d u v : ℕ} (hp : p.Prime)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (he : 4 * (d * (u * v)) = p + u + v) : Nat.Coprime u v := by
  have hfirst := typeB_first_denominator_lt hp.two_le hd hu hv he
  have hule : u ≤ d*u*v := by
    have hdu : u ≤ d*u := Nat.le_mul_of_pos_left u hd
    exact hdu.trans (Nat.le_mul_of_pos_right (d*u) hv)
  apply Nat.coprime_of_dvd
  intro q hq hqu hqv
  have hleft : q ∣ 4*(d*(u*v)) := by
    obtain ⟨r,hr⟩ := hqu
    refine ⟨4*d*r*v,?_⟩
    rw [hr]
    ring
  have hsum : q ∣ u+v := Nat.dvd_add hqu hqv
  rw [he] at hleft
  have hqp : q ∣ p := by
    have hh := Nat.dvd_sub hleft hsum
    simpa [Nat.add_assoc] using hh
  have hqe : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  subst q
  exact (Nat.not_dvd_of_pos_of_lt hu (by omega)) hqu

private theorem typeA_denominator_dvd_largest {d u v a : ℕ}
    (h : a ∈ [d * u, d * v, d * u * v]) : a ∣ d * u * v := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨v,rfl⟩
  · exact ⟨u,by ring⟩
  · exact dvd_rfl

/-- Necessity concerns one and the same solution triple, as in the source. -/
theorem sharedAB_implies_divisor_prime {p : ℕ} (hp : p.Prime) (h : SharedAB p) :
    ∃ d : ℕ, 0 < d ∧ (4*d-1) ∣ p+1 := by
  obtain ⟨d,u,v,D,U,V,hA,hD,hU,hV,hB,hperm⟩ := h
  have hmaxpos : 0 < d*u*v := Nat.mul_pos (Nat.mul_pos hA.1 hA.2.1) hA.2.2.1
  have hB1mem : D*U*p ∈ [d*u,d*v,d*u*v] := hperm.mem_iff.mpr (by simp)
  have hB1le : D*U*p ≤ d*u*v :=
    Nat.le_of_dvd hmaxpos (typeA_denominator_dvd_largest hB1mem)
  have hpB1 : p ≤ D*U*p := by
    exact Nat.le_mul_of_pos_left p (Nat.mul_pos hD hU)
  have hB0lt : D*U*V < p := typeB_first_denominator_lt hp.two_le hD hU hV hB
  have hmaxmem : d*u*v ∈ [D*U*V,D*U*p,D*V*p] := hperm.mem_iff.mp (by simp)
  have hcop := prime_typeB_parameters_coprime hp hD hU hV hB
  have hboth := typeB_equation_both_congruences hD hU hV hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmaxmem
  rcases hmaxmem with hzero | hone | htwo
  · omega
  · have hothermem : D*V*p ∈ [d*u,d*v,d*u*v] := hperm.mem_iff.mpr (by simp)
    have hdiv : D*V*p ∣ D*U*p := by
      rw [← hone]
      exact typeA_denominator_dvd_largest hothermem
    have hcancel : (D*p)*V ∣ (D*p)*U := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hdiv
    have hVU : V ∣ U := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hD hp.pos) hcancel
    have hVone : V=1 := Nat.eq_one_of_dvd_coprimes hcop hVU dvd_rfl
    refine ⟨D,hD,?_⟩
    simpa only [hVone,Nat.mul_one] using hboth.2
  · have hdiv : D*U*p ∣ D*V*p := by
      rw [← htwo]
      exact typeA_denominator_dvd_largest hB1mem
    have hcancel : (D*p)*U ∣ (D*p)*V := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hdiv
    have hUV : U ∣ V := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hD hp.pos) hcancel
    have hUone : U=1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hUV
    refine ⟨D,hD,?_⟩
    simpa only [hUone,Nat.mul_one] using hboth.1

end ESExperiment
