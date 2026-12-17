/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements
import ErdosStrausCongruences_Lopez_2024.Work.Elementary
import ErdosStrausCongruences_Lopez_2024.Work.TypeBFractions
import ErdosStrausCongruences_Lopez_2024.Work.AdditionalProofs
import ErdosStrausCongruences_Lopez_2024.Work.Extensions
import ErdosStrausCongruences_Lopez_2024.Work.PrimeClassification
import ErdosStrausCongruences_Lopez_2024.Work.TypeAEquivalence
import ErdosStrausCongruences_Lopez_2024.Work.Consecutive
import ErdosStrausCongruences_Lopez_2024.Work.PrimeSigma
import ErdosStrausCongruences_Lopez_2024.Work.SharedAB
import ErdosStrausCongruences_Lopez_2024.Work.SourceAlignment
import ErdosStrausCongruences_Lopez_2024.Work.SourceSigmaAlignment
import ErdosStrausCongruences_Lopez_2024.Work.CongruenceAlignment

/-! Closed proofs of complete entry targets. Partial results are explicitly named separately. -/
namespace ESExperiment
namespace Proven

theorem solution_swap_xy {p x y z : Nat} (h : Solution p x y z) : Solution p y x z := by
  obtain ⟨hp, hx, hy, hz, he⟩ := h
  exact ⟨hp, hy, hx, hz, by nlinarith only [he]⟩
theorem solution_swap_yz {p x y z : Nat} (h : Solution p x y z) : Solution p x z y := by
  obtain ⟨hp, hx, hy, hz, he⟩ := h
  exact ⟨hp, hx, hz, hy, by nlinarith only [he]⟩

theorem item01 : Items.item01 := by
  intro p
  constructor
  · rintro ⟨x, y, z, hs⟩
    by_cases hxy : x ≤ y
    · by_cases hyz : y ≤ z
      · exact ⟨x, y, z, hs, hxy, hyz⟩
      · by_cases hxz : x ≤ z
        · exact ⟨x, z, y, solution_swap_yz hs, hxz, by omega⟩
        · exact ⟨z, x, y, solution_swap_xy (solution_swap_yz hs), by omega, hxy⟩
    · by_cases hxz : x ≤ z
      · exact ⟨y, x, z, solution_swap_xy hs, by omega, hxz⟩
      · by_cases hyz : y ≤ z
        · exact ⟨y, z, x, solution_swap_yz (solution_swap_xy hs), hyz, by omega⟩
        · exact ⟨z, y, x, solution_swap_xy (solution_swap_yz (solution_swap_xy hs)),
            by omega, by omega⟩
  · rintro ⟨x, y, z, hs, _, _⟩
    exact ⟨x, y, z, hs⟩

theorem item02 : Items.item02 := hasES_iff_fraction
theorem item03 : Items.item03 := by
  intro p x y z ho
  exact ⟨⟨fun h => h.2, fun h => ⟨ho.1,h⟩⟩,
    ⟨fun h => h.2, fun h => ⟨ho.1,h⟩⟩⟩

theorem item04 : Items.item04 :=
  ⟨hasTypeA_iff_ACriterion_prime,
    fun _ _ _ hw hd hr => hasTypeA_of_two_mod_three_divisor hw hd hr⟩

theorem item05 : Items.item05 := by
  intro k t w _ hw hd hr
  obtain ⟨hD,hN,hc⟩ := typeA_congruence_of_divisor_parameters hw hd hr
  obtain ⟨hu,hv,he⟩ := typeA_explicit_cleared_witness (by omega : 0<4*k+1) hD hN hc
  simpa [TypeAWith,TypeAParameterU,Nat.add_comm,Nat.mul_comm] using
    (show TypeAWith (4*k+1) ((k+1+t)/w)
      (TypeAParameterU (4*k+1) ((k+1+t)/w) ((w+1)/(3+4*t)))
      ((4*k+1)*((w+1)/(3+4*t))) from ⟨hD,hu,hv,he⟩)

theorem item06 : Items.item06 := by
  intro k w hw hr
  exact Elementary.exists_prime_factor_of_divisor_two_mod_three hw hr

theorem item07 : Items.item07 := by
  intro k t w _ hw hd hr
  obtain ⟨hD,hN,hc⟩ := typeA_congruence_of_divisor_parameters hw hd hr
  simpa [TypeAParameterU,Nat.add_comm,Nat.mul_comm] using
    typeA_explicit_parameters_coprime hD hN hc

theorem item08 : Items.item08 := fun _ _ _ _ hp huv h => prime_sorted_typeAWith_typeII hp h huv
theorem typeA_from_nondivisibility : ∀ p d u v : Nat, Nat.Prime p → p ≠ 2 →
    ¬ p ∣ d*u → TypeAWith p d u v →
    p ∣ v ∧ TypeII p (d*u) (d*v) (d*u*v) := by
  intro p d u v hp hp2 hnot hA
  have hn4 : ¬ p ∣ 4 := by
    intro hh
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 by simpa using hh)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hdiv : p ∣ 4*(d*(u*v)) := by rw [hA.2.2.2]; exact dvd_mul_right p _
  have hdiv' : p ∣ 4*(d*u)*v := by simpa [Nat.mul_assoc] using hdiv
  have hpv : p ∣ v := by
    rcases hp.dvd_mul.mp hdiv' with hh | hh
    · rcases hp.dvd_mul.mp hh with h4 | hdu
      · exact False.elim (hn4 h4)
      · exact False.elim (hnot hdu)
    · exact hh
  refine ⟨hpv, typeAWith_solution hp.pos hA, ?_, ?_, hp.coprime_iff_not_dvd.mpr hnot⟩
  · exact Nat.gcd_eq_left (dvd_mul_of_dvd_right hpv d)
  · exact Nat.gcd_eq_left (dvd_mul_of_dvd_right hpv (d*u))
theorem item09 : Items.item09 := by
  intro k d u v hp hnot hA
  exact typeA_from_nondivisibility (4*k+1) d u v hp (by omega) hnot hA

theorem item10 : Items.item10 := by
  refine ⟨?_,ordered_solution_two_exists,?_,exists_number_without_typeII⟩
  · intro p d u v hp huv h
    exact prime_sorted_typeAWith_typeII hp h huv
  · intro x y z h
    exact ordered_solution_two_unique h

theorem item11 : Items.item11 := by
  refine ⟨?_, item10.1⟩
  intro p hp
  constructor
  · rintro ⟨d, u, v, h⟩
    exact ⟨d, u, v, h.1, h.2.1, h.2.2.1, typeAWith_solution hp h⟩
  · rintro ⟨d, u, v, hd, hu, hv, hs⟩
    refine ⟨d, u, v, hd, hu, hv, ?_⟩
    apply (typeA_fraction_equation_iff hp hd hu hv).mp
    simpa only [Nat.cast_mul] using
      ((solution_iff_fraction p (d*u) (d*v) (d*u*v)).mp hs).2.2.2.2

theorem item12 : Items.item12 := by
  constructor
  · intro n hn ho h3
    exact Elementary.square_mod_twentyFour_source n hn ho h3
  · intro p hp h3
    exact Elementary.prime_square_mod_twentyFour hp h3

theorem item13 : Items.item13 := by
  intro p d u v m hp hm huv hA
  have hscaled := typeAWith_scale (by omega : 0<m) hA
  have hs := typeAWith_solution (Nat.mul_pos (by omega) hp.pos) hscaled
  have hgpos : 0<Nat.gcd p (d*u) := Nat.gcd_pos_of_pos_left _ hp.pos
  have hbound : m≤Nat.gcd (m*p) (m*d*u) := by
    rw [Nat.mul_assoc,Nat.gcd_mul_left]
    exact Nat.le_mul_of_pos_right m hgpos
  refine ⟨prime_sorted_typeAWith_typeII hp hA huv,hscaled,hs,hbound,?_⟩
  intro hii
  have hcop := hii.2.2.2
  omega

theorem item16 : Items.item16 := by norm_num [Items.item16, Solution]
theorem item17 : Items.item17 := by norm_num [Items.item17, Solution]

theorem item18 : Items.item18 := by
  intro p hp
  constructor
  · rintro ⟨d, hd, u, v, hu, hv, he⟩
    exact ⟨d, u, v, hd, hu, hv, typeBWith_solution hp hd hu hv he⟩
  · rintro ⟨d, u, v, hd, hu, hv, hs⟩
    refine ⟨d, hd, u, v, hu, hv, ?_⟩
    apply (typeBFraction_equation_iff hp hd hu hv).mp
    simpa only [Nat.cast_mul] using
      ((solution_iff_fraction p (d*u*v) (d*u*p) (d*v*p)).mp hs).2.2.2.2

theorem item19 : Items.item19 :=
  ⟨fun p d hp hd => typeBAt_iff_congruence p d hp.pos hd,
    fun p hp => typeB_iff_exists_congruence p hp.pos,
    fun _ _ _ _ hp hd hu hv he => prime_typeBWith_typeII hp hd hu hv he⟩

theorem item24 : Items.item24 := fun k hp =>
  (typeB_iff_factorCondition k).trans (factorCondition_iff_individual_prime k hp)

theorem item25 : Items.item25 := typeB_iff_factorCondition
theorem item26 : Items.item26 := by
  refine ⟨⟨2,by decide,typeB_two⟩,⟨6,by decide,by decide,typeB_six⟩,?_⟩
  exact ⟨2,2,1,1,1,by decide,by decide,by decide,by decide,by decide,
    by decide,by norm_num [Solution],not_typeB_four⟩

theorem item31 : Items.item31 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n _ v
    rfl
  · intro n x y z _
    rfl
  · intro n _ v he
    exact SigmaSource.projection_mem_surface_of_central_equation he
  · intro n _ domain hcentral
    exact ⟨SigmaSource.projectionOnDomain n domain hcentral,
      fun v => SigmaSource.projectionOnDomain_value n domain hcentral v⟩

theorem item32 : Items.item32 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n b c d hn hb hc hd he
    exact sigma_a_one_typeA hn hb hc hd he
  · intro n a c d hn ha hc hd he
    exact sigma_b_one_typeA hn ha hc hd he
  · intro n a b d _ ha hb _ he
    exact sigma_c_one_typeBAt ha hb he
  · intro n a b c d hn ha hb hc hd he
    exact positive_sigma_typeII_iff hn ha hb hc hd he
  · intro p a b c d hp ha hb hc hd he
    exact prime_sigma_coprime hp ha hb hc hd he
  · exact ⟨6,1,1,1,2,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩

theorem item34 : Items.item34 := by
  intro x y t
  constructor <;> dsimp [R, P, Q] <;> ring

theorem polynomial_eq_iff_nat (x y t : Nat) (hy : 0 < y) :
    P x y t = Q x y t ↔ x = 1 := by
  by_cases hx : x = 0
  · subst x
    norm_num [P, Q]
    omega
  · have hx' : (0 : ℤ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
    have hy' : (0 : ℤ) < y := by exact_mod_cast hy
    simpa only [SourcePolynomial.P, SourcePolynomial.Q, P, Q, Nat.cast_eq_one] using
      (SourcePolynomial.P_eq_Q_iff (x := (x : ℤ)) (y := (y : ℤ)) (t := (t : ℤ)) hx' hy')

theorem item35 : Items.item35 := by
  refine ⟨?_, ?_, polynomial_eq_iff_nat, ?_⟩
  · intro y t
    simp [P, Q]
  · intro x y t hy he
    have hx := (polynomial_eq_iff_nat x y t hy).mp he
    subst x
    simp [P, Q]
  · intro p y t hp he
    exact sharedAB_of_P_one hp.pos he

theorem item36 : Items.item36 := ⟨item34, item35⟩
theorem item37 : Items.item37 := by
  constructor
  · intro p d u v hp hr h
    exact typeA_multiplier_bound_prime_modFour hp hr h
  · exact ⟨13, 2, 2, 13, by decide, by decide,
      typeA_multiplier_bound_attained_thirteen.1, typeA_multiplier_bound_attained_thirteen.2⟩

theorem item38 : Items.item38 := fun _ _ _ _ _ hw hd hr => typeA_t_bound hw hd hr

theorem item39 : Items.item39 := by
  constructor
  · intro u
    dsimp
    have hw : (3*u+1)+1+u = 4*u+2 := by omega
    simpa only [hw, Nat.add_sub_cancel] using typeA_t_bound_attained u
  · exact ⟨6,by decide,by decide,by decide,by decide⟩

theorem item40 : Items.item40 :=
  ⟨fun _ _ _ _ ho hd hu hv he => typeB_witness_d_bound ho hd hu hv he,
    fun _ _ _ _ ha hb hd hs => typeB_t_bound ha hb hd hs⟩
theorem item41 : Items.item41 := by
  constructor
  · intro p d u v _ ho hd hu hv he
    exact typeB_witness_d_bound ho hd hu hv he
  · exact ⟨13, 2, 1, 2, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
theorem item42 : Items.item42 := by
  intro k t a b hp _ ha hb haN hbN hsum
  exact typeB_t_bound ha hb
    (individual_factors_product_dvd_prime hp ha hb haN hbN hsum) hsum

theorem item43 : Items.item43 :=
  ⟨fun _ _ _ _ _ hd hn hu => source_companion_congruence_iff hd hn hu,
    fun _ _ _ hp hd hn h => source_companion_data hp hd hn h⟩

theorem item44 : Items.item44 := by
  refine ⟨fun _ _ _ _ _ hd hn hu => source_companion_congruence_iff hd hn hu,?_⟩
  intro p d n hp hd hn h
  obtain ⟨hu,he⟩ := swapWitness_spec hp hd hn h
  refine ⟨swapWitness_involutive hp hd hn h,typeBWith_solution hp hd hu hn he,?_⟩
  have hc : d*n*SwapWitness p d n = d*SwapWitness p d n*n := by ring
  rw [hc]
  exact List.Perm.cons _ (List.Perm.swap _ _ [])

theorem item45 : Items.item45 :=
  ⟨fun _ _ _ _ hd hu hv he => typeB_equation_both_congruences hd hu hv he, by decide⟩
theorem item51 : Items.item51 := by
  refine ⟨?_,?_,?_⟩
  · intro x y t
    dsimp [S,R,P]
    ring
  · intro s t hs
    simpa only [SourcePolynomial.P,SourcePolynomial.S,SourcePolynomial.R,P,S,R] using
      source_explicit_polynomial_pair s t hs
  · intro s hs bound
    obtain ⟨a,b,hba,_,ha,hb,he,hsa,hsb⟩ := arbitrarily_large_ES_pairs s bound hs
    exact ⟨a,b,hba,ha,hb,he,hsa,hsb⟩

theorem item53 : Items.item53 := by
  intro length
  obtain ⟨a, ha, h⟩ := arbitrary_consecutive_ES (length+2)
  refine ⟨a+2, by omega, ?_⟩
  intro i hi
  have hh := h (i+2) (by omega)
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
theorem item52 : Items.item52 := item53

theorem item55 : Items.item55 :=
  ⟨fun p hp => hasTypeA_iff_exists_congruence_prime p hp,
    fun _ _ _ _ hp h => prime_typeA_parameters_coprime hp h,item10.1⟩

theorem item56 : Items.item56 := by
  intro p d hp hd
  exact typeBFractionAt_iff_congruence p d hp hd

theorem item57 : Items.item57 := fun _ => Iff.rfl

/-- General signed identity; the source remark uses its zero-difference case. -/
theorem corrected_polynomial_difference (x y t : ℤ) :
    P x y t - Q x y t = -4*y*(x+1)*(x-1) := by dsimp [P, Q]; ring

/-- The unconditional signed identity would be false; the source remark is conditional. -/
theorem printed_unconditional_sign_identity_is_false :
    P 2 1 0 - Q 2 1 0 ≠ 4*(1:ℤ)*(2+1)*(2-1) := by norm_num [P, Q]

/-- This is only the existence part of item19, without its prime classification. -/
theorem item19_existence : ∀ p d : Nat, Nat.Prime p → 0 < d →
    (TypeBAt p d ↔ BCongruence p d) :=
  fun p d hp hd => typeBAt_iff_congruence p d hp.pos hd

end Proven
end ESExperiment
