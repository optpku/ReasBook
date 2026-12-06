/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRFNMass
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- An accepted trial has the original trial mass on the acceptance event, normalized by
that event's probability. -/
private theorem sourceAcceptedLaw_measure_inter {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (p : PMF α) (A S : Set α) (hA : 0 < p.toMeasure A) :
    (sourceAcceptedLaw p A hA).toMeasure S = p.toMeasure (A ∩ S) / p.toMeasure A := by
  classical
  rw [PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum p (A ∩ S), div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  have hx : (sourceAcceptedLaw p A hA) x =
      if x ∈ A then p x / p.toMeasure A else 0 := rfl
  by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;>
    simp [hx, hxA, hxS, div_eq_mul_inv]


/-- Accepted RFN outputs carry the complete prime factorization and their products are uniformly distributed. -/
theorem rfn_uniform_factored_output (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    (∀ t : ℕ, 1 ≤ t → t ≤ m →
      ((sourceRFNFinalLaw m).map List.prod) t = (m : ℝ≥0∞)⁻¹) ∧
    (sourceRFNFinalLaw m).toMeasure {ns |
      (∀ p ∈ ns, p.Prime) ∧ 1 ≤ ns.prod ∧ ns.prod ≤ m ∧
      ∀ p : ℕ, p.Prime → ns.count p = ns.prod.factorization p} = 1 := by
  classical
  let p := sourceRFNTrialLaw m
  let A := sourceRFNAccept m
  let q := sourceAcceptedLaw p A (sourceRFNAccept_positive m)
  let factors : SourceRSPath m × Fin m → List ℕ := fun o => sourceRFNFactors o.1
  constructor
  · intro t ht htm
    change ((q.map factors).map List.prod) t = _
    rw [PMF.map_comp, ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t),
      PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (measurableSet_singleton t)]
    change q.toMeasure (sourceRFNTrialProduct m t) = _
    change (sourceAcceptedLaw p A (sourceRFNAccept_positive m)).toMeasure
      (sourceRFNTrialProduct m t) = _
    rw [sourceAcceptedLaw_measure_inter, sourceRFN_accepted_product_mass m t ht htm, sourceRFN_accept_mass m]
    have hg0 : sourceRFNGFactor m ≠ 0 := (sourceRFN_accept_mass m) ▸ (sourceRFNAccept_positive m).ne'
    have hgTop : sourceRFNGFactor m ≠ ∞ := (sourceRFN_accept_mass m) ▸ measure_ne_top p.toMeasure A
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hg0 hgTop, one_mul]
  · let S : Set (List ℕ) := {ns | (∀ p ∈ ns, p.Prime) ∧ 1 ≤ ns.prod ∧ ns.prod ≤ m ∧
        ∀ p : ℕ, p.Prime → ns.count p = ns.prod.factorization p}
    change (q.map factors).toMeasure S = 1
    apply (PMF.toMeasure_apply_eq_one_iff (q.map factors) (Set.to_countable S).measurableSet).2
    intro ns hns
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hns
    have hA : o ∈ A := by
      by_contra hn
      have hz : q o = 0 := if_neg hn
      exact ((PMF.mem_support_iff _ _).mp ho) hz
    have hprime (p : ℕ) (hp : p ∈ factors o) : p.Prime :=
      of_decide_eq_true (List.mem_filter.mp hp).2
    have hpos : 0 < (factors o).prod := List.prod_pos fun p hp => (hprime p hp).pos
    have hp := Nat.primeFactorsList_unique rfl hprime
    exact ⟨hprime, hpos, hA.1, fun p _ =>
      ((List.perm_iff_count.mp hp) p).trans Nat.primeFactorsList_count_eq⟩

end AntStatements.Ch9
