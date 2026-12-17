/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Proofs
import ErdosStrausCongruences_Lopez_2024.Work.TypeIIEgyptian
import ErdosStrausCongruences_Lopez_2024.Work.SmallTypeII
import ErdosStrausCongruences_Lopez_2024.Work.SourceCounterexample
import ErdosStrausCongruences_Lopez_2024.Work.JacobiObstruction
import ErdosStrausCongruences_Lopez_2024.Work.TypeCConstruction
import ErdosStrausCongruences_Lopez_2024.Work.PolynomialClassification
import ErdosStrausCongruences_Lopez_2024.Work.Coverage
import ErdosStrausCongruences_Lopez_2024.Work.SharedABForward
import ErdosStrausCongruences_Lopez_2024.Work.TypeIIPolynomialForward
import ErdosStrausCongruences_Lopez_2024.Work.TypeIIPolynomialReverse

namespace ESExperiment.Proven

theorem item14 : Items.item14 := by
  refine ⟨fun _ _ _ h => hasTypeA_of_ACriterion h,
    hasTypeA_twentyFive,not_ACriterion_six,?_⟩
  intro d u v _ hii
  exact not_hasTypeII_twentyFive ⟨d*u,d*v,d*u*v,hii⟩

theorem item20 : Items.item20 :=
  ⟨fun p hp => typeB_iff_exists_congruence p hp,
    ⟨2,1,1,source_six_non_typeII_B_witness⟩,
    not_typeB_fifteen,item10.1,
    fun _ _ _ _ hp hd hu hv he => prime_typeBWith_typeII hp hd hu hv he⟩

theorem item21_refuted : ¬ Items.item21 := source_item21_false
theorem item22 : Items.item22 := fun s _ => not_typeB_square s
theorem item23 : Items.item23 := by
  intro d n hd hn
  exact ⟨jacobi_negative_parameter hd hn, fun hq =>
    ⟨jacobi_parameter_one hd hn, prime_parameter_quadraticResidue hd hn hq⟩⟩

theorem item46 : Items.item46 := by
  intro p hp
  constructor
  · exact sharedAB_implies_divisor_prime hp
  · rintro ⟨d, hd, hdiv⟩
    exact sharedAB_of_divisor hp.pos hd hdiv

theorem item48 : Items.item48 := all_typeC_equivalences

theorem item49 : Items.item49 := by
  intro k d m hd hm hdiv
  dsimp
  obtain ⟨hx, hlt, _, hfirst, hsecond, heven, hodd, hhalf⟩ :=
    typeC_congruence_root_pair hd hm hdiv
  exact ⟨jacobi_negative_one_parameter hd hm,
    typeC_congruence_not_quadraticResidue hd hm hdiv,
    2*d, hx, hlt, Nat.mod_eq_zero_of_dvd hfirst, Nat.mod_eq_zero_of_dvd hsecond,
    Or.inl ⟨heven, hodd, by omega, hhalf⟩⟩

theorem item54 : Items.item54 := ESExperiment.hasTypeII_iff_coprime_egyptian2

theorem item33_AB : ∀ p : Nat, Nat.Prime p → p % 4 = 1 →
    (InP p ↔ TypeB p) ∧ (InQ p ↔ HasTypeA p) :=
  fun _ hp hmod => ⟨inP_iff_typeB hp.pos hmod, inQ_iff_hasTypeA_prime hp hmod⟩

/-- All three classifications are proved locally, including parameter recovery. -/
theorem item33 : Items.item33 := fun _p hp hmod =>
  ⟨inP_iff_typeB hp.pos hmod, inQ_iff_hasTypeA_prime hp hmod,
    ⟨fun h => inR_implies_hasTypeII_prime hp h, hasTypeII_implies_inR hmod⟩⟩

theorem item47 : Items.item47 := by
  refine ⟨item33,item34,?_,?_,?_⟩
  · intro x z t
    simp [R]
  · intro p x y t hp hmod he
    rw [(item34 x y t).2] at he
    exact (inQ_iff_hasTypeA_prime hp hmod).mp ⟨x,y,t,he⟩
  · intro p x y t hp hmod he
    rw [(item34 x y t).1] at he
    exact (inP_iff_typeB hp.pos hmod).mp ⟨x,y,t,he⟩

end ESExperiment.Proven
