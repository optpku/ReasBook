/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Probability
import UnitaryCoprimePairs_LiuLu_2026.Paper.AnalyticStatements
import UnitaryCoprimePairs_LiuLu_2026.Paper.LocalProofExtensions
import UnitaryCoprimePairs_LiuLu_2026.Paper.LocalDependence

open MeasureTheory
namespace Paper

/-! Attach the small proof modules to the original paper definitions. These
are proved bridges, not replacements for the false literal source formulas. -/

theorem pairNeighborhood_card_le (m : ℕ) (i j : Fin m) :
    (pairNeighborhood m i j).card ≤ 4*m :=
  LocalProofExtensions.card_pairNeighborhood_le_four_mul m i j

theorem pairNeighborhood_self_mem {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    (i,j) ∈ pairNeighborhood m i j :=
  LocalProofExtensions.self_mem_pairNeighborhood i j hij

theorem unitaryLocal_difference_correct (p : ℝ) (hp : 2 ≤ p) :
    unitaryLocalA p - unitaryLocalC p^2 =
      (p-1)^2 / p^3 * (1/(p^2+p+1) - 1/(p*(p+1)^2)) :=
  LocalProofExtensions.unitaryLocal_difference_correct p hp

theorem unitaryLocal_difference_pos (p : ℝ) (hp : 2 ≤ p) :
    0 < unitaryLocalA p - unitaryLocalC p^2 :=
  LocalProofExtensions.unitaryLocal_difference_pos p hp

theorem centeredIndicator_integral_zero (kind : PairKind) (l : ℕ) {m n : ℕ}
    (hn : 0 < n) (i j : Fin m) :
    (∫ x, LocalProofExtensions.centeredIndicator kind l i j x
      ∂(sampleLaw m n hn : Measure (Sample m n))) = 0 := by
  rw [← average_eq_integral_sampleLaw]
  exact LocalProofExtensions.average_centeredIndicator_eq_zero kind l hn i j

theorem centeredIndicator_integral_abs_cube_le (kind : PairKind) (l : ℕ) {m n : ℕ}
    (hn : 0 < n) (i j : Fin m) :
    (∫ x, |LocalProofExtensions.centeredIndicator kind l i j x|^3
      ∂(sampleLaw m n hn : Measure (Sample m n))) ≤ 1 := by
  rw [← average_eq_integral_sampleLaw]
  exact LocalProofExtensions.centeredIndicator_abs_cube_average_le_one kind l hn i j

theorem centeredIndicator_integral_fourth_le (kind : PairKind) (l : ℕ) {m n : ℕ}
    (hn : 0 < n) (i j : Fin m) :
    (∫ x, LocalProofExtensions.centeredIndicator kind l i j x^4
      ∂(sampleLaw m n hn : Measure (Sample m n))) ≤ 1 := by
  rw [← average_eq_integral_sampleLaw]
  exact LocalProofExtensions.centeredIndicator_fourth_average_le_one kind l hn i j

end Paper
