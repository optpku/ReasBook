/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance

/-!
# Product laws and the subadditivity of statistical distance

The reusable law-level core of Theorem 8.8.5 (book Theorem 8.34). For finite value types `S i` and
laws `p : ∀ i, PMF (S i)`, the product law `PMF.productLaw p` has point masses
`t ↦ ∏ i, p i (t i)` on the product `∀ i, S i`. Its statistical distance from another product law is
bounded by the sum of the coordinate statistical distances.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u v

namespace ProbabilityTheory

namespace PMF

variable {n : ℕ} {S : Fin n → Type v}

/-- The product law of a finite family `p : ∀ i, PMF (S i)` of probability mass functions: on the
product `∀ i, S i` its point mass at `t` is `∏ i, p i (t i)`. The normalization proof is an explicit
mathematical input. -/
noncomputable def productLaw [∀ i, Fintype (S i)] (p : ∀ i, PMF (S i))
    (h_prod : ∑ t : ∀ i, S i, ∏ i, p i (t i) = 1) : PMF (∀ i, S i) :=
  PMF.ofFinset (fun t ↦ ∏ i, p i (t i)) Finset.univ h_prod
    (fun t ht ↦ absurd (Finset.mem_univ t) ht)

/-- Defining value of `PMF.productLaw`: its point mass at `t` is the product of the coordinate point
masses `∏ i, p i (t i)`. -/
theorem productLaw_apply [∀ i, Fintype (S i)] (p : ∀ i, PMF (S i))
    (h_prod : ∑ t : ∀ i, S i, ∏ i, p i (t i) = 1) (t : ∀ i, S i) :
    productLaw p h_prod t = ∏ i, p i (t i) := by
  rw [productLaw, PMF.ofFinset_apply]

namespace StatisticalDistance

/-- The law of the finite tuple `ω ↦ fun i ↦ X i ω` under `P`: the pushforward of `P` along the
tuple map. This is the law of `(X 1, …, X n)`. -/
noncomputable def tupleLaw {Ω : Type u} (P : PMF Ω) (X : ∀ i : Fin n, Ω → S i) :
    PMF (∀ i, S i) :=
  P.map fun ω i ↦ X i ω

/-- Defining equation of `PMF.StatisticalDistance.tupleLaw`: it is the pushforward of `P` along the
tuple map `ω ↦ fun i ↦ X i ω`. -/
theorem tupleLaw_def {Ω : Type u} (P : PMF Ω) (X : ∀ i : Fin n, Ω → S i) :
    tupleLaw P X = P.map (fun ω i ↦ X i ω) := by
  unfold tupleLaw
  rfl

/-- Normalization of the product of the marginal laws: the total mass of the point masses
`t ↦ ∏ i, p i (t i)` on the product `∀ i, S i` is `1`. This supplies the explicit normalization
input of `productLaw` and `pi_law_statisticalDistance_le_sum`, in particular for the marginals
`p i = P.map (X i)` of a law `P`. -/
theorem tupleLaw_productLaw_normalization [∀ i, Fintype (S i)] (p : ∀ i, PMF (S i)) :
    ∑ t : ∀ i, S i, ∏ i, p i (t i) = 1 := by
  rw [← Fintype.prod_sum]
  have hsum (i : Fin n) : (∑ t, p i t) = 1 := by
    simpa only [tsum_fintype] using (p i).tsum_coe
  simp only [hsum, Finset.prod_const_one]

private theorem sum_real_mass {T : Type*} [Fintype T] (p : PMF T) :
    (∑ t, (p t).toReal) = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun t _ ↦ p.apply_ne_top t), h, ENNReal.toReal_one]

private theorem one_sub_statisticalDistance_eq_sum_min {T : Type*} [Fintype T] (p q : PMF T) :
    1 - p.statisticalDistance q = ∑ t, min (p t).toReal (q t).toReal := by
  have hAbs (t : T) :
      |(p t).toReal - (q t).toReal| =
        (p t).toReal + (q t).toReal - 2 * min (p t).toReal (q t).toReal := by
    rcases le_total (p t).toReal (q t).toReal with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring
  unfold PMF.statisticalDistance
  simp_rw [hAbs]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_real_mass, sum_real_mass]
  ring

private theorem one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hNonneg : ∀ i, 0 ≤ f i) (hBound : ∀ i, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hProd : ∏ j ∈ s, f j ≤ 1 :=
      Finset.prod_le_one (fun j _ ↦ hNonneg j) (fun j _ ↦ hBound j)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hBound i)) (sub_nonneg.mpr hProd)]

/-- Theorem 8.8.5 (law-level form): the statistical distance between the product laws of two
families `p` and `q` of probability mass functions is at most the sum of the coordinate statistical
distances, `Δ[p₀ ⊗ ⋯ ⊗ pₙ₋₁; q₀ ⊗ ⋯ ⊗ qₙ₋₁] ≤ ∑ i, Δ[pᵢ; qᵢ]`. The normalization proof of the
second family is an explicit input; no relation between `p i` and `q i` is assumed. -/
theorem pi_law_statisticalDistance_le_sum [∀ i, Fintype (S i)]
    (p q : ∀ i, PMF (S i))
    (h_prod_p : ∑ t : ∀ i, S i, ∏ i, p i (t i) = 1)
    (h_prod_q : ∑ t : ∀ i, S i, ∏ i, q i (t i) = 1) :
    (productLaw p h_prod_p).statisticalDistance
        (productLaw q h_prod_q) ≤
      ∑ i, (p i).statisticalDistance (q i) := by
  classical
  let overlap (i : Fin n) (t : S i) := min (p i t).toReal (q i t).toReal
  let c (i : Fin n) := ∑ t, overlap i t
  have hc₀ (i : Fin n) : 0 ≤ c i :=
    Finset.sum_nonneg fun _ _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hc₁ (i : Fin n) : c i ≤ 1 := calc
    _ ≤ ∑ t, (p i t).toReal := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = 1 := sum_real_mass (p i)
  have hc_eq (i : Fin n) : 1 - c i = (p i).statisticalDistance (q i) := by
    rw [show c i = 1 - (p i).statisticalDistance (q i) from
      (one_sub_statisticalDistance_eq_sum_min (p i) (q i)).symm]
    ring
  have hOverlap :
      (∏ i, c i) ≤ 1 - (productLaw p h_prod_p).statisticalDistance (productLaw q h_prod_q) := by
    rw [one_sub_statisticalDistance_eq_sum_min, show (∏ i, c i) =
      ∑ t : ∀ i, S i, ∏ i, overlap i (t i) from Fintype.prod_sum overlap]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simp only [productLaw_apply, ENNReal.toReal_prod]
    exact le_min
      (Finset.prod_le_prod (fun i _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun i _ ↦ min_le_left _ _))
      (Finset.prod_le_prod (fun i _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun i _ ↦ min_le_right _ _))
  calc
    _ ≤ 1 - ∏ i, c i := by linarith
    _ ≤ ∑ i, (1 - c i) := one_sub_prod_le_sum_one_sub Finset.univ c hc₀ hc₁
    _ = _ := Finset.sum_congr rfl fun i _ ↦ hc_eq i

end StatisticalDistance

end PMF

end ProbabilityTheory
