/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceLeftoverHash
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8

private theorem finite_product_mass_sub_bound {T : Type*} [Fintype T]
    (n : ℕ) (a b : Fin n → T → ℝ)
    (an : ∀ i t, 0 ≤ a i t) (bn : ∀ i t, 0 ≤ b i t)
    (ha : ∀ i, ∑ t, a i t = 1) (hb : ∀ i, ∑ t, b i t = 1) :
    (∑ y : Fin n → T, |(∏ i, a i (y i)) - ∏ i, b i (y i)|) ≤
      ∑ i, ∑ t, |a i t - b i t| := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let e : T × (Fin n → T) ≃ (Fin (n+1) → T) :=
      { toFun := fun x => Fin.cons x.1 x.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := by
          intro x
          simp
        right_inv := by
          intro f
          funext j
          exact Fin.cases (by simp) (fun i => by simp) j }
    let A (y : Fin n → T) := ∏ i : Fin n, a i.succ (y i)
    let B (y : Fin n → T) := ∏ i : Fin n, b i.succ (y i)
    have hA (y : Fin n → T) : 0 ≤ A y := Finset.prod_nonneg fun i _ => an i.succ _
    have hsumA : ∑ y : Fin n → T, A y = 1 := by
      unfold A
      rw [← Fintype.prod_sum]
      simp only [ha, Finset.prod_const_one]
    have hterm (t : T) (y : Fin n → T) :
        |a 0 t * A y - b 0 t * B y| ≤ |a 0 t - b 0 t| * A y + b 0 t * |A y - B y| := by
      rw [show a 0 t * A y - b 0 t * B y =
        (a 0 t - b 0 t) * A y + b 0 t * (A y - B y) by ring]
      refine (abs_add_le ..).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (bn 0 t), abs_of_nonneg (hA y)]
    have hsum : (∑ t : T, ∑ y : Fin n → T, |a 0 t * A y - b 0 t * B y|) ≤
        (∑ t : T, |a 0 t - b 0 t|) + ∑ y : Fin n → T, |A y - B y| := by
      calc
        _ ≤ ∑ t : T, ∑ y : Fin n → T, (|a 0 t - b 0 t| * A y + b 0 t * |A y - B y|) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y _ => hterm t y
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsumA, mul_one,
            ← Finset.sum_mul, hb, one_mul]
    rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change (∑ t : T, ∑ y : Fin n → T, |a 0 t * A y - b 0 t * B y|) ≤ _
    refine hsum.trans (add_le_add_right ?_ _)
    exact ih (fun i => a i.succ) (fun i => b i.succ) (fun i => an i.succ)
      (fun i => bn i.succ) (fun i => ha i.succ) (fun i => hb i.succ)

private theorem repeatedHashMass_toReal {R S T : Type*} [Fintype R] [Nonempty R] [Fintype S]
    [Fintype T] [DecidableEq T] (n : ℕ) (hash : R → S → T) (p : Fin n → PMF S)
    (r : R) (y : Fin n → T) :
    (independentRepeatedHashLaw n hash p (r,y)).toReal =
      (Fintype.card R : ℝ)⁻¹ *
        ∏ i, ∑ s, if hash r s = y i then (p i s).toReal else 0 := by
  classical
  let w (i : Fin n) (s : S) : ℝ≥0∞ := if hash r s = y i then p i s else 0
  have hprod (x : Fin n → S) : ∏ i, w i (x i) =
      if ∀ i, hash r (x i) = y i then ∏ i, p i (x i) else 0 := by
    by_cases h : ∀ i, hash r (x i) = y i
    · simp [w,h]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hi])
  have hr : independentRepeatedHashLaw n hash p (r,y) =
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∏ i, ∑ s, w i s := by
    rw [independentRepeatedHashLaw, PMF.ofFintype_apply, Fintype.prod_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => (hprod x).symm
  rw [hr, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro s _
    simp only [w]
    split_ifs <;> simp
  · intro s _
    simp only [w]
    split_ifs <;> simp [PMF.apply_ne_top]

/-- The repeated-output leftover hash bound retains a common uniform key and independent inputs. -/
theorem repeated_leftover_hash_bound {R S T : Type*} [Fintype R] [Nonempty R]
    [Fintype S] [Fintype T] [Nonempty T] [DecidableEq T]
    (n : ℕ) (hash : R → S → T) (p : Fin n → PMF S) (α : ℝ) (hα : 0 ≤ α)
    (β : ℝ) (hβ : ∀ i, sourceCollisionProbability (p i) ≤ β)
    (hhash : ∀ s t, s ≠ t →
      ((Finset.univ.filter (fun r => hash r s = hash r t)).card : ℝ) / Fintype.card R ≤
        (1 + α) / Fintype.card T) :
    (independentRepeatedHashLaw n hash p).statisticalDistance
        (PMF.uniformOfFintype (R × (Fin n → T))) ≤
      (n : ℝ) / 2 * Real.sqrt ((Fintype.card T : ℝ) * β + α) := by
  classical
  let k : ℝ := Fintype.card R
  let m : ℝ := Fintype.card T
  let a (i : Fin n) (r : R) (t : T) : ℝ := ∑ s, if hash r s = t then (p i s).toReal else 0
  let b (_ : Fin n) (_ : T) : ℝ := m⁻¹
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have am (i : Fin n) (r : R) : ∑ t, a i r t = 1 := by
    unfold a
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, pmf_sum_mass_toReal]
  have bm (i : Fin n) : ∑ t, b i t = 1 := by
    simp only [b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm.ne'
  have ann (i : Fin n) (r : R) (t : T) : 0 ≤ a i r t := by
    apply Finset.sum_nonneg
    intro s _
    split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  have bnn (i : Fin n) (t : T) : 0 ≤ b i t := (inv_pos.mpr hm).le
  have hu (r : R) (y : Fin n → T) :
      (PMF.uniformOfFintype (R × (Fin n → T)) (r,y)).toReal = k⁻¹ * ∏ i, b i (y i) := by
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Nat.cast_mul, show b = fun _ _ => m⁻¹ from rfl,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, inv_pow]
    change (k * m ^ n)⁻¹ = k⁻¹ * (m ^ n)⁻¹
    field_simp [hk.ne', hm.ne']
  have hs (r : R) (t : T) :
      (PMF.uniformOfFintype (R × T) (r,t)).toReal = k⁻¹ * m⁻¹ := by
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod,
      Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    change (k*m)⁻¹ = k⁻¹ * m⁻¹
    field_simp [hk.ne', hm.ne']
  have mass (i : Fin n) (r : R) (t : T) :
      (independentHashLaw hash (p i) (r,t)).toReal = k⁻¹ * a i r t :=
    independentHashLaw_apply_toReal hash (p i) r t
  have repeated (r : R) (y : Fin n → T) :
      (independentRepeatedHashLaw n hash p (r,y)).toReal = k⁻¹ * ∏ i, a i r (y i) :=
    repeatedHashMass_toReal n hash p r y
  have single (i : Fin n) :
      (independentHashLaw hash (p i)).statisticalDistance (PMF.uniformOfFintype (R × T)) =
        2⁻¹ * (k⁻¹ * ∑ r : R, ∑ t : T, |a i r t - b i t|) := by
    unfold PMF.statisticalDistance
    rw [Fintype.sum_prod_type]
    simp only [mass, hs, ← mul_sub, abs_mul, abs_of_nonneg (inv_pos.mpr hk).le,
      ← Finset.mul_sum, b]
  have point (r : R) := finite_product_mass_sub_bound n (fun i => a i r) b
    (fun i => ann i r) bnn (fun i => am i r) bm
  have partition :
      (independentRepeatedHashLaw n hash p).statisticalDistance
          (PMF.uniformOfFintype (R × (Fin n → T))) ≤
        ∑ i, (independentHashLaw hash (p i)).statisticalDistance (PMF.uniformOfFintype (R × T)) := by
    simp_rw [single]
    unfold PMF.statisticalDistance
    rw [Fintype.sum_prod_type]
    simp only [repeated, hu, ← mul_sub, abs_mul, abs_of_nonneg (inv_pos.mpr hk).le,
      ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hk).le
    calc
      _ ≤ ∑ r : R, ∑ i, ∑ t, |a i r t - b i t| := Finset.sum_le_sum fun r _ => point r
      _ = _ := Finset.sum_comm
  refine partition.trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (2 : ℝ)⁻¹ * Real.sqrt (m * β + α) := by
      apply Finset.sum_le_sum
      intro i _
      refine (independentHashLaw_distance_bound hash (p i) α hα hhash).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.sqrt_le_sqrt
      linarith [mul_le_mul_of_nonneg_left (hβ i) hm.le]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end AntStatements.Ch8
