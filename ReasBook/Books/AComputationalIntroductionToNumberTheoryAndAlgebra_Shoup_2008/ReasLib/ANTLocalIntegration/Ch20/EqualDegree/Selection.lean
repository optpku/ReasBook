/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SampleLaw
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace ANTLocal.Ch20.EqualDegreeOutput

open ANTLocal.Ch20 Polynomial
open scoped Classical BigOperators

theorem monic_irr_pairwise_coprime {I F : Type*} [Field F] (p : I → F[X])
    (mon : ∀ i, (p i).Monic) (irr : ∀ i, Irreducible (p i))
    (injective : Function.Injective p) : Pairwise (fun i j => IsCoprime (p i) (p j)) := by
  intro i j ne
  apply (irr i).coprime_iff_not_dvd.mpr
  intro dvd
  have a := associated_of_dvd_dvd dvd ((irr i).dvd_symm (irr j) dvd)
  exact ne (injective (eq_of_monic_of_associated (mon i) (mon j) a))

theorem monicGCD_spec {F : Type*} [Field F] [DecidableEq F] (a g : F[X]) (hg : g.Monic) :
    (monicGCD a g).Monic ∧ ∀ q : F[X], q ∣ monicGCD a g ↔ q ∣ a ∧ q ∣ g := by
  let d := EuclideanDomain.gcd a g
  have dg : d ∣ g := EuclideanDomain.gcd_dvd_right _ _
  have dn : d ≠ 0 := fun hz => hg.ne_zero (zero_dvd_iff.mp (hz ▸ dg))
  have e : monicGCD a g = normalize d := by
    change d * C d.leadingCoeff⁻¹ = normalize d
    rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero dn]
  rw [e]
  refine ⟨(normalize_eq_self_iff_monic (by simpa using dn)).mp (normalize_idem d), ?_⟩
  intro q
  rw [dvd_normalize_iff]
  exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _), h.trans dg⟩,
    fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩

/-- The normalized Euclidean GCD chooses exactly the displayed irreducibles
which divide the test polynomial. This proof uses no project placeholder. -/
theorem monicGCD_filter_product {I F : Type*} [Fintype I] [Field F] [DecidableEq F]
    (p : I → F[X]) (mon : ∀ i, (p i).Monic) (irr : ∀ i, Irreducible (p i))
    (cop : Pairwise fun i j => IsCoprime (p i) (p j)) (v : F[X]) :
    monicGCD v (∏ i, p i) = ∏ i ∈ Finset.univ.filter (fun i => p i ∣ v), p i := by
  classical
  let g := ∏ i,p i
  let d := monicGCD v g
  let yes := Finset.univ.filter (fun i => p i ∣ v)
  let no := Finset.univ.filter (fun i => ¬ p i ∣ v)
  let a := ∏ i ∈ yes,p i
  let b := ∏ i ∈ no,p i
  have prod : a * b = g := Finset.prod_filter_mul_prod_filter_not _ _ _
  have hg : g.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => mon i
  have ha : a.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => mon i
  obtain ⟨hm, hD⟩ := monicGCD_spec v g hg
  have ddvd : d ∣ g := ((hD d).mp dvd_rfl).2
  have av : a ∣ v := Finset.prod_dvd_of_coprime
    (fun i _ j _ ne => cop ne) (fun i hi => (Finset.mem_filter.mp hi).2)
  have ad : a ∣ d := (hD a).2 ⟨av, prod ▸ dvd_mul_right a b⟩
  have db : IsCoprime d b := by
    apply IsCoprime.prod_right
    intro i hi
    apply IsCoprime.symm
    apply (irr i).coprime_iff_not_dvd.mpr
    intro hd
    exact (Finset.mem_filter.mp hi).2 ((hD (p i)).mp hd).1
  have da : d ∣ a := db.dvd_of_dvd_mul_right (prod.symm ▸ ddvd)
  exact eq_of_monic_of_associated hm ha (associated_of_dvd_dvd da ad)

theorem filtered_monic_prod_degree {I F : Type*} [Field F] (p : I → F[X]) (s : Finset I) (k : ℕ)
    (mon : ∀ i, (p i).Monic) (deg : ∀ i, (p i).natDegree=k) :
    (∏ i∈s, p i).natDegree = k*s.card := by
  rw [Polynomial.natDegree_prod_of_monic s p (fun i _ => mon i)]
  simp [deg, mul_comm]

/-- Exact degrees of both real polynomial outputs of one GCD split. -/
theorem monicGCD_filter_degrees {I F : Type*} [Fintype I] [Field F] [DecidableEq F]
    (p : I → F[X]) (v : F[X]) (k : ℕ)
    (mon : ∀ i, (p i).Monic) (irr : ∀ i, Irreducible (p i)) (deg : ∀ i, (p i).natDegree = k)
    (cop : Pairwise fun i j => IsCoprime (p i) (p j)) :
    (monicGCD v (∏ i,p i)).natDegree =
      k * (Finset.univ.filter (fun i => p i ∣ v)).card ∧
    ((∏ i,p i)/monicGCD v (∏ i,p i)).natDegree =
      k * (Finset.univ.filter (fun i => ¬ p i ∣ v)).card := by
  classical
  let A := Finset.univ.filter (fun i => p i ∣ v)
  let B := Finset.univ.filter (fun i => ¬ p i ∣ v)
  let a := ∏ i ∈ A,p i
  let b := ∏ i ∈ B,p i
  let g := ∏ i,p i
  have prod : a*b=g := Finset.prod_filter_mul_prod_filter_not _ _ _
  have nza : a ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ => mon i).ne_zero
  have d : monicGCD v g = a := monicGCD_filter_product p mon irr cop v
  have q : g/a=b := by
    rw [← prod, mul_div_cancel_left₀ _ nza]
  exact ⟨d ▸ filtered_monic_prod_degree p A k mon deg,
    by change (g / monicGCD v g).natDegree = k*B.card
       rw [d,q]
       exact filtered_monic_prod_degree p B k mon deg⟩

theorem selectedDivisor_iff_of_remainder {I F : Type*} [Fintype I] [Field F]
    (p : I → F[X]) (raw reduced : F[X]) (equiv : (∏ i,p i) ∣ raw-reduced) (i : I) :
    p i ∣ reduced ↔ p i ∣ raw := by
  have dv : p i ∣ ∏ i,p i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have diff := dv.trans equiv
  exact ⟨fun h => by simpa using dvd_add diff h,
    fun h => by simpa using dvd_sub h diff⟩

end ANTLocal.Ch20.EqualDegreeOutput
end
