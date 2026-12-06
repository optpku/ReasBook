/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_9_1
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_9_2
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1_Randomness
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch8.Theorem_8_9_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_4_Collision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- The actual joint law of a uniform independent key and the hash of a source. -/
def independentHashLaw {R S T : Type*} [Fintype R] [Nonempty R]
    [Fintype S] [Fintype T] [DecidableEq T]
    (hash : R → S → T) (p : PMF S) : PMF (R × T) :=
  PMF.ofFintype
    (fun o => (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ s, if hash o.1 s = o.2 then p s else 0)
    (by exact (by
        calc
          _ = ∑ _r : R, (Fintype.card R : ℝ≥0∞)⁻¹ * 1 := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro r _
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
            simpa only [tsum_fintype] using p.tsum_coe
          _ = 1 := by
            simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)))

/-- A single uniform key is reused on mutually independent source draws. -/
def independentRepeatedHashLaw {R S T : Type*} [Fintype R] [Nonempty R]
    [Fintype S] [Fintype T] [DecidableEq T] (n : ℕ)
    (hash : R → S → T) (p : Fin n → PMF S) : PMF (R × (Fin n → T)) :=
  PMF.ofFintype
    (fun o => (Fintype.card R : ℝ≥0∞)⁻¹ *
      ∑ x : Fin n → S, if ∀ i, hash o.1 (x i) = o.2 i then ∏ i, p i (x i) else 0)
    (by exact (by
        classical
        calc
          _ = ∑ _r : R, (Fintype.card R : ℝ≥0∞)⁻¹ * 1 := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro r _
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            simp only [← funext_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
            rw [← Fintype.prod_sum]
            apply Finset.prod_eq_one
            intro i _
            simpa only [tsum_fintype] using (p i).tsum_coe
          _ = 1 := by
            simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)))

/-- Collision probability is the sum of squared source masses. -/
def sourceCollisionProbability {S : Type*} [Fintype S] (p : PMF S) : ℝ :=
  ∑ s, (p s).toReal ^ 2

theorem pmf_sum_mass_toReal {A : Type*} [Fintype A] (p : PMF A) :
    ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), h, ENNReal.toReal_one]

theorem independentHashLaw_apply_toReal {R S T : Type*} [Fintype R] [Nonempty R] [Fintype S]
    [Fintype T] [DecidableEq T] (hash : R → S → T) (p : PMF S) (r : R) (t : T) :
    (independentHashLaw hash p (r,t)).toReal =
      (Fintype.card R : ℝ)⁻¹ * ∑ s, if hash r s = t then (p s).toReal else 0 := by
  rw [independentHashLaw, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  · intro s _
    split_ifs <;> simp [p.apply_ne_top]

theorem independentHashLaw_collision_bound {R S T : Type*} [Fintype R] [Nonempty R]
    [Fintype S] [Fintype T] [Nonempty T] [DecidableEq T]
    (hash : R → S → T) (p : PMF S) (α : ℝ) (hα : 0 ≤ α)
    (hhash : ∀ a b, a ≠ b →
      ((Finset.univ.filter (fun r => hash r a = hash r b)).card : ℝ) / Fintype.card R ≤
         (1 + α) / Fintype.card T) :
    sourceCollisionProbability (independentHashLaw hash p) ≤
      ((Fintype.card T : ℝ) * sourceCollisionProbability p + 1 + α) /
        ((Fintype.card R : ℝ) * Fintype.card T) := by
  classical
  let k : ℝ := Fintype.card R
  let m : ℝ := Fintype.card T
  let w (s : S) : ℝ := (p s).toReal
  let u (r : R) (t : T) (s : S) : ℝ := if hash r s = t then w s else 0
  let c (a b : S) : ℝ := (Finset.univ.filter (fun r => hash r a = hash r b)).card
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ s, w s = 1 := pmf_sum_mass_toReal p
  have hw₀ (s : S) : 0 ≤ w s := ENNReal.toReal_nonneg
  have expand (r : R) (a b : S) : ∑ t : T, u r t a * u r t b =
      if hash r a = hash r b then w a * w b else 0 := by
    by_cases h : hash r a = hash r b
    · have he (t : T) : u r t a * u r t b = if hash r b = t then w a * w b else 0 := by
        simp only [u, h]
        split_ifs <;> simp
      simp only [he, h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ha : hash r a = t
      · have hb : hash r b ≠ t := fun hb => h (ha.trans hb.symm)
        simp [u, ha, hb]
      · simp [u, ha]
  have row (r : R) : ∑ t : T, (∑ s, u r t s)^2 =
      ∑ a : S, ∑ b : S, if hash r a = hash r b then w a * w b else 0 := by
    simp only [pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => expand r a b
  have counted (a b : S) :
      ∑ r : R, (if hash r a = hash r b then w a * w b else 0) = c a b * (w a * w b) := by
    simp only [c, Finset.sum_ite, Finset.sum_const, mul_zero, add_zero, nsmul_eq_mul]
  have sum_rows : ∑ r : R, (∑ t : T, (∑ s, u r t s)^2) =
      ∑ a : S, ∑ b : S, c a b * (w a * w b) := by
    simp only [row]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => counted a b
  have term (a b : S) :
      c a b * (w a * w b) ≤ ((if a = b then k * (w a * w b) else 0)
           + (((1+α)/m)*k) * (w a * w b)) := by
    have hnn := mul_nonneg (hw₀ a) (hw₀ b)
    by_cases hab : a = b
    · subst b
      simp only [c, eq_self, Finset.filter_true, Finset.card_univ, if_true]
      apply le_add_of_nonneg_right
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) hm.le) hk.le) hnn
    · rw [if_neg hab, zero_add]
      apply mul_le_mul_of_nonneg_right _ hnn
      exact (div_le_iff₀ hk).mp (hhash a b hab)
  have term_sum :
      ∑ a : S, (∑ b : S, ((if a = b then k * (w a * w b) else 0) +
          (((1+α)/m)*k) * (w a * w b))) =
      k * (∑ a, w a ^ 2) + (((1 + α)/m)*k) := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum, hw, mul_one, pow_two]
  have hexact : sourceCollisionProbability (independentHashLaw hash p) =
      k⁻¹ ^ 2 * (∑ a : S, ∑ b : S, c a b * (w a * w b)) := by
    unfold sourceCollisionProbability
    rw [Fintype.sum_prod_type]
    simp only [independentHashLaw_apply_toReal, mul_pow, ← Finset.mul_sum]
    change k⁻¹ ^ 2 * (∑ r : R, ∑ t : T, (∑ s, u r t s)^2) = _
    rw [sum_rows]
  calc
    sourceCollisionProbability (independentHashLaw hash p) =
        k⁻¹ ^ 2 * (∑ a : S, ∑ b : S, c a b * (w a * w b)) := hexact
    _ ≤ k⁻¹ ^ 2 * (k * (∑ a, w a ^ 2) + (((1 + α)/m)*k)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← term_sum]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => term a b
    _ = ((Fintype.card T : ℝ) * sourceCollisionProbability p + 1 + α) /
          ((Fintype.card R : ℝ) * Fintype.card T) := by
      change _ = (m * (∑ a, w a^2) + 1 + α) / (k*m)
      field_simp [hk.ne', hm.ne'] <;> ring

theorem collisionProbability_eq_sourceCollisionProbability {A : Type*} [Fintype A] (p : PMF A) :
    p.collisionProbability = sourceCollisionProbability p := by
  unfold PMF.collisionProbability PMF.selfCollision sourceCollisionProbability
  rw [ENNReal.toReal_sum (fun a _ => ENNReal.pow_ne_top (p.apply_ne_top a))]
  simp only [ENNReal.toReal_pow]

private theorem distanceFromUniform_eq_statisticalDistance {A : Type*} [Fintype A] [Nonempty A]
    (p : PMF A) : p.statisticalDistance (PMF.uniformOfFintype A) = p.distanceFromUniform := by
  unfold PMF.statisticalDistance PMF.distanceFromUniform
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem independentHashLaw_distance_bound {R S T : Type*} [Fintype R] [Nonempty R]
    [Fintype S] [Fintype T] [Nonempty T] [DecidableEq T]
    (hash : R → S → T) (p : PMF S) (α : ℝ) (hα : 0 ≤ α)
    (hhash : ∀ a b, a ≠ b →
      ((Finset.univ.filter (fun r => hash r a = hash r b)).card : ℝ) / Fintype.card R ≤
         (1 + α) / Fintype.card T) :
    (independentHashLaw hash p).statisticalDistance (PMF.uniformOfFintype (R × T)) ≤
      2⁻¹ * Real.sqrt ((Fintype.card T : ℝ) * sourceCollisionProbability p + α) := by
  rw [distanceFromUniform_eq_statisticalDistance]
  have hC : 0 < Fintype.card (R × T) := Fintype.card_pos
  refine (PMF.distanceFromUniform_le_half_sqrt_card_mul_sub_one hC _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  rw [collisionProbability_eq_sourceCollisionProbability]
  have hm : 0 < (Fintype.card (R × T) : ℝ) := Nat.cast_pos.mpr hC
  have hb := independentHashLaw_collision_bound hash p α hα hhash
  have he := (le_div_iff₀ hm).mp (by simpa only [Fintype.card_prod, Nat.cast_mul] using hb)
  linarith

end AntStatements.Ch8
