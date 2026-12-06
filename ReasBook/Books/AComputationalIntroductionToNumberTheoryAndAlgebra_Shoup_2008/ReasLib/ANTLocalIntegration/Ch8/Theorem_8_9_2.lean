/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1_Randomness
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_9_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1_Randomness
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch8.Theorem_8_9_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_4_Collision

/-!
# Theorem 8.9.2: collision probability bounds the distance from uniform

The source statement (Theorem 8.36 in §8.9, item label `Theorem 8.9.2`) concerns a random variable
`X` taking values in a finite set `S` of size `m > 0`. Since the collision probability `β` and the
distance from uniform `δ` depend only on the law `X`, the statement is phrased for a law
`p : PMF S` on a finite type `S`:

* `β` is `PMF.collisionProbability p`, i.e. `∑ s, (p s) ^ 2` (a real view of `PMF.selfCollision`);
* `δ` is `PMF.distanceFromUniform p`, i.e. `2⁻¹ * ∑ s, |p s - 1 / m|`, which is the statistical
  distance `Δ[p; uniform]` via `PMF.distanceFromUniform_eq_statisticalDistance_uniform`;
* `m` is `Fintype.card S`.

The bound is `δ ≤ 2⁻¹ * Real.sqrt (m * β - 1)`, proved under the radicand side condition
`1 ≤ m * β` in the companion below; that condition is a consequence of Theorem 8.9.1 (1).
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- Theorem 8.9.2, source numbering Theorem 8.36: for a law `p` on a finite value set `S` of size
`m > 0` with collision probability `β` and distance `δ` from uniform, one has
`δ ≤ 2⁻¹ * Real.sqrt (m * β - 1)`. -/
theorem distanceFromUniform_le_half_sqrt_card_mul_sub_one
    [Fintype S] (hS : 0 < Fintype.card S) (p : PMF S) :
    p.distanceFromUniform ≤ 2⁻¹ * Real.sqrt ((Fintype.card S : ℝ) * p.collisionProbability - 1) :=
  by
    let m : ℝ := Fintype.card S
    let w : S → ℝ := fun s => (p s).toReal
    let d : S → ℝ := fun s => w s - m⁻¹
    have hm : m ≠ 0 := (Nat.cast_pos.mpr hS : 0 < (Fintype.card S : ℝ)).ne'
    have hw : ∑ s, w s = 1 := by
      have h := p.tsum_coe
      rw [tsum_fintype] at h
      rw [show (∑ s, w s) = (∑ s, p s).toReal from
        (ENNReal.toReal_sum (fun s _ => p.apply_ne_top s)).symm, h, ENNReal.toReal_one]
    have hb : p.collisionProbability = ∑ s, (w s)^2 := by
      unfold PMF.collisionProbability PMF.selfCollision
      rw [ENNReal.toReal_sum (fun s _ => ENNReal.pow_ne_top (p.apply_ne_top s))]
      simp only [w, ENNReal.toReal_pow]
    have hexp (s : S) : d s ^ 2 = w s ^ 2 - (2 * m⁻¹) * w s + (m⁻¹) ^ 2 := by
      dsimp [d]
      ring
    have hd : m * (∑ s, d s ^ 2) = m * (∑ s, w s ^ 2) - 1 := by
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change m * ((∑ s, w s ^ 2) - 2 * m⁻¹ * 1 + m * m⁻¹ ^ 2) = _
      field_simp [hm] <;> ring
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s : S => (1 : ℝ)) (fun s : S => |d s|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs] at hc
    change 2⁻¹ * (∑ s, |d s|) ≤ 2⁻¹ * Real.sqrt (m * p.collisionProbability - 1)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.le_sqrt_of_sq_le
    rw [hb, ← hd]
    exact hc

/-- Radicand-explicit variant of the collision-probability bound: for a law `p` on a
finite value set of size `m > 0` it is enough to assume `1 ≤ m * β`. -/
theorem distanceFromUniform_le_sqrt_card_mul_collisionProbability_sub_one
    [Fintype S] (hS : 0 < Fintype.card S) (p : PMF S)
    (hβ : 1 ≤ (Fintype.card S : ℝ) * p.collisionProbability) :
    p.distanceFromUniform ≤ 2⁻¹ * Real.sqrt ((Fintype.card S : ℝ) * p.collisionProbability - 1) :=
  by
    exact distanceFromUniform_le_half_sqrt_card_mul_sub_one hS p

end PMF

end ProbabilityTheory
