/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Model
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Additional proved bridges. These helper lemmas do not replace or weaken
any source-facing Statement. In particular the raw 4m-7 and local-factor
identity remain separately refuted in their original files. -/
namespace Paper
namespace LocalProofExtensions

/-- The identical explicit neighborhood formula is repeated locally to keep
this helper independent of the much larger Gaussian/Stein statement module.
It is definitionally equal to Paper.pairNeighborhood when both are imported. -/
def pairNeighborhood (m : ℕ) (i j : Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧
    (p.1 = i ∨ p.1 = j ∨ p.2 = i ∨ p.2 = j))

/-- Local copies of the exact source factor formulas, keeping the proof module
independent of the unproved analytic statement collection. -/
noncomputable def unitaryLocalC (p : ℝ) : ℝ := 1-1/(p*(p+1))+1/(p^2*(p+1))
noncomputable def unitaryLocalA (p : ℝ) : ℝ :=
  1-2/(p*(p+1))+2/(p^2*(p+1))+(p-1)^2/(p^3*(p^2+p+1))

/-- Four rows/columns cover the ordered-pair dependency neighborhood.
The upper bound is sufficient in Stein's estimate and avoids relying on the
incorrect exact count printed in the PDF. -/
theorem card_pairNeighborhood_le_four_mul (m : ℕ) (i j : Fin m) :
    (pairNeighborhood m i j).card ≤ 4*m := by
  classical
  let s : Finset (Fin m) := {i,j}
  let U : Finset (Fin m) := Finset.univ
  have hsub : pairNeighborhood m i j ⊆ (U.product s) ∪ (s.product U) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2.2
    rcases hp' with h | h | h | h
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨by simp [s,h], Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨by simp [s,h], Finset.mem_univ _⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [s,h]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [s,h]⟩)
  have hcard : s.card ≤ 2 := by
    change ({i,j} : Finset (Fin m)).card ≤ 2
    exact Finset.card_le_two
  calc
    (pairNeighborhood m i j).card ≤ ((U.product s) ∪ (s.product U)).card :=
      Finset.card_le_card hsub
    _ ≤ (U.product s).card + (s.product U).card := Finset.card_union_le _ _
    _ = m * s.card + s.card * m := by simp [U]
    _ ≤ m*2+2*m := Nat.add_le_add
      (Nat.mul_le_mul_left m hcard) (Nat.mul_le_mul_right m hcard)
    _ = 4*m := by omega

/-- The index pair belongs to its own neighborhood when its coordinates differ. -/
theorem self_mem_pairNeighborhood {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    (i,j) ∈ pairNeighborhood m i j := by
  simp [pairNeighborhood, hij]

/-- Monotonicity for the concrete finite averaging operation. -/
theorem average_mono {m n : ℕ} {f g : Sample m n → ℝ}
    (h : ∀ x, f x ≤ g x) : average f ≤ average g := by
  unfold average
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x))
    (pow_nonneg (Nat.cast_nonneg n) m)

/-- A positive coordinate range gives a genuine probability average. -/
theorem average_const {m n : ℕ} (hn : 0 < n) (c : ℝ) :
    average (fun _ : Sample m n => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [average, Nat.cast_pow, hn']

/-- Finite averages preserve addition and subtraction. -/
theorem average_add {m n : ℕ} (f g : Sample m n → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, add_div]

theorem average_sub {m n : ℕ} (f g : Sample m n → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, sub_div]

theorem average_mul_const {m n : ℕ} (f : Sample m n → ℝ) (c : ℝ) :
    average (fun x => f x * c) = average f * c := by
  unfold average
  rw [← Finset.sum_mul]
  ring

/-- The exact second-moment identity needed at the beginning of (3.7). -/
theorem average_centered_square {m n : ℕ} (hn : 0 < n) (f : Sample m n → ℝ) :
    average (fun x => (f x - average f)^2) =
      average (fun x => f x^2) - average f^2 := by
  calc
    average (fun x => (f x - average f)^2) =
      average (fun x => f x^2 - f x * (2*average f) + average f^2) := by
        congr 1
        funext x
        ring
    _ = _ := by
      rw [average_add, average_sub, average_mul_const, average_const hn]
      ring

theorem variance_eq_second_moment_sub_square (kind : PairKind) (l m n : ℕ)
    (hn : 0 < n) : variance kind l m n =
      average (fun x => count kind l m n x^2) - expectation kind l m n^2 := by
  exact average_centered_square hn (count kind l m n)

/-- Every source indicator takes values in [0,1]. -/
theorem indicator_bounds (kind : PairKind) (l : ℕ) {m n : ℕ}
    (x : Sample m n) (i j : Fin m) :
    0 ≤ indicator kind l x i j ∧ indicator kind l x i j ≤ 1 := by
  by_cases h : pairGCD kind (value x i) (value x j) = l <;> simp [indicator,h]

/-- The finite mean of an indicator also belongs to [0,1]. -/
theorem indicator_average_bounds (kind : PairKind) (l : ℕ) {m n : ℕ}
    (hn : 0 < n) (i j : Fin m) :
    0 ≤ average (fun x : Sample m n => indicator kind l x i j) ∧
    average (fun x : Sample m n => indicator kind l x i j) ≤ 1 := by
  constructor
  · have h := average_mono (f := fun _ : Sample m n => (0:ℝ))
      (g := fun x => indicator kind l x i j) (fun x => (indicator_bounds kind l x i j).1)
    simpa [average_const hn] using h
  · have h := average_mono (f := fun x : Sample m n => indicator kind l x i j)
      (g := fun _ => (1:ℝ)) (fun x => (indicator_bounds kind l x i j).2)
    simpa [average_const hn] using h

noncomputable def centeredIndicator (kind : PairKind) (l : ℕ) {m n : ℕ}
    (i j : Fin m) (x : Sample m n) : ℝ :=
  indicator kind l x i j - average (fun y : Sample m n => indicator kind l y i j)

/-- Centering gives exactly the zero-mean input required by Stein's theorem. -/
theorem average_centeredIndicator_eq_zero (kind : PairKind) (l : ℕ) {m n : ℕ}
    (hn : 0 < n) (i j : Fin m) :
    average (centeredIndicator kind l i j : Sample m n → ℝ) = 0 := by
  unfold centeredIndicator
  rw [average_sub, average_const hn]
  exact sub_self _

/-- The bound on the centered indicators used in the proof of Theorem1.1. -/
theorem abs_centeredIndicator_le_one (kind : PairKind) (l : ℕ) {m n : ℕ}
    (hn : 0 < n) (i j : Fin m) (x : Sample m n) :
    |centeredIndicator kind l i j x| ≤ 1 := by
  have hx := indicator_bounds kind l x i j
  have hm := indicator_average_bounds kind l hn i j
  unfold centeredIndicator
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- No assumed moment estimate: it follows from pointwise boundedness. -/
theorem centeredIndicator_abs_cube_average_le_one (kind : PairKind) (l : ℕ) {m n : ℕ}
    (hn : 0 < n) (i j : Fin m) :
    average (fun x : Sample m n => |centeredIndicator kind l i j x|^3) ≤ 1 := by
  have h := average_mono (f := fun x : Sample m n => |centeredIndicator kind l i j x|^3)
    (g := fun _ => (1:ℝ)) (fun x => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_centeredIndicator_le_one kind l hn i j x) 3)
  simpa [average_const hn] using h

/-- Fourth moment in the precise, unsigned form appearing in Stein's bound. -/
theorem centeredIndicator_fourth_average_le_one (kind : PairKind) (l : ℕ) {m n : ℕ}
    (hn : 0 < n) (i j : Fin m) :
    average (fun x : Sample m n => centeredIndicator kind l i j x^4) ≤ 1 := by
  have h := average_mono (f := fun x : Sample m n => centeredIndicator kind l i j x^4)
    (g := fun _ => (1:ℝ)) (fun x => by
      have habs := pow_le_pow_left₀ (abs_nonneg _)
        (abs_centeredIndicator_le_one kind l hn i j x) 4
      have heq : |centeredIndicator kind l i j x|^4 = centeredIndicator kind l i j x^4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity)]
      simpa [heq] using habs)
  simpa [average_const hn] using h

/-- Summing the bounded third moments gives the O(m^2) quantity in the
paper's application of Stein's bound. No independence is needed for this step. -/
theorem centeredIndicator_abs_cube_sum_le_square (kind : PairKind) (l m n : ℕ)
    (hn : 0 < n) :
    (∑ i : Fin m, ∑ j : Fin m,
      if i ≠ j then average (fun x : Sample m n => |centeredIndicator kind l i j x|^3)
        else 0) ≤ (m:ℝ)^2 := by
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i ≠ j
      · simpa [h] using centeredIndicator_abs_cube_average_le_one kind l hn i j
      · simp [h]
    _ = (m:ℝ)^2 := by simp [pow_two]

/-- The fourth-moment sum has the same elementary upper bound. -/
theorem centeredIndicator_fourth_sum_le_square (kind : PairKind) (l m n : ℕ)
    (hn : 0 < n) :
    (∑ i : Fin m, ∑ j : Fin m,
      if i ≠ j then average (fun x : Sample m n => centeredIndicator kind l i j x^4)
        else 0) ≤ (m:ℝ)^2 := by
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i ≠ j
      · simpa [h] using centeredIndicator_fourth_average_le_one kind l hn i j
      · simp [h]
    _ = (m:ℝ)^2 := by simp [pow_two]

/-- Correct candidate identity for the local-factor subtraction. This has
its own name and does not change the literal PDF identity. -/
theorem unitaryLocal_difference_correct (p : ℝ) (hp : 2 ≤ p) :
    unitaryLocalA p - unitaryLocalC p^2 =
      (p-1)^2 / p^3 * (1/(p^2+p+1) - 1/(p*(p+1)^2)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p+1 ≠ 0 := by linarith
  have hp2 : p^2+p+1 ≠ 0 := by nlinarith [sq_nonneg p]
  unfold unitaryLocalA unitaryLocalC
  field_simp [hp0, hp1, hp2]
  ring

/-- The intended local positivity is true for every real p >= 2. -/
theorem unitaryLocal_difference_pos (p : ℝ) (hp : 2 ≤ p) :
    0 < unitaryLocalA p - unitaryLocalC p^2 := by
  rw [unitaryLocal_difference_correct p hp]
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hpden : 0 < p^2+p+1 := by positivity
  have hp2 : 4 ≤ p^2 := by nlinarith
  have hp3 : 0 < p^3 := by positivity
  have hlt : p^2+p+1 < p*(p+1)^2 := by nlinarith
  apply mul_pos (div_pos (by positivity) hp3)
  exact sub_pos.mpr (one_div_lt_one_div_of_lt hpden hlt)

end LocalProofExtensions
end Paper
