/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_1.ch8_sec8_1_theorem_8_2
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Pi

section Remark86

variable {mIneq mEq : ℕ}

/- Remark 8.6 is a `bridge/view` recall, not a new owner declaration: for the inequality block,
admissible multipliers are exactly the vectors in the nonnegative orthant
`Set.Ici (0 : Fin mIneq → ℝ)`, while the equality multipliers remain unrestricted, i.e. they range
over the whole space `Set.univ : Set (Fin mEq → ℝ)`. -/
#check (Set.Ici (0 : Fin mIneq → ℝ))
#check (Set.univ : Set (Fin mEq → ℝ))

/-- Membership in the nonnegative orthant of `Fin mIneq → ℝ` is coordinatewise nonnegativity. -/
theorem mem_nonnegative_orthant_iff
    (lambdaIneq : Fin mIneq → ℝ) :
    lambdaIneq ∈ Set.Ici (0 : Fin mIneq → ℝ) ↔ ∀ i : Fin mIneq, 0 ≤ lambdaIneq i := by
  rw [Set.mem_Ici, Pi.le_def]
  simp

/-- Equality-constraint multipliers are unrestricted: every vector of `Fin mEq → ℝ` lies in the
whole-space admissible set. -/
theorem mem_unrestricted_multiplier_space
    (lambdaEq : Fin mEq → ℝ) :
    lambdaEq ∈ (Set.univ : Set (Fin mEq → ℝ)) := by
  simp

end Remark86

open scoped Matrix
namespace Lagrangian86
variable {m n : ℕ} (E : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)

/-- Append a reversed copy of each equality row and zeros for other rows. -/
def rows : Matrix (Fin (m+m)) (Fin n) ℝ :=
  Matrix.of (Fin.append (fun i => A i) (fun i => if i ∈ E then -A i else 0))

def rhs : Fin (m+m) → ℝ := Fin.append b (fun i => if i ∈ E then -b i else 0)

def prices (u : Fin (m+m) → ℝ) : Fin m → ℝ :=
  fun i => u (Fin.castAdd m i) - if i ∈ E then u (Fin.natAdd m i) else 0

def admissible : Set (Fin m → ℝ) := {l | ∀ i, i ∉ E → 0 ≤ l i}

def region (Q : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | x ∈ convexHull ℝ Q ∧ A *ᵥ x ≤ b ∧ ∀ i ∈ E, (A *ᵥ x) i = b i}

lemma region_eq (Q : Set (Fin n → ℝ)) :
    convex_hull_feasible_set (rows E A) (rhs E b) Q = region E A b Q := by
  ext x
  rw [mem_convex_hull_feasible_set_iff]
  constructor
  · rintro ⟨hx,h⟩
    have h₁ (i : Fin m) : (A *ᵥ x) i ≤ b i := by
      simpa only [rows,rhs,Matrix.mulVec,Matrix.of_apply,Fin.append_left]
        using h (Fin.castAdd m i)
    refine ⟨hx,h₁,fun i hi => le_antisymm (h₁ i) ?_⟩
    simpa only [rows,rhs,Matrix.mulVec,Matrix.of_apply,Fin.append_right,
      if_pos hi, neg_dotProduct, neg_le_neg_iff] using h (Fin.natAdd m i)
  · rintro ⟨hx,h₁,h₂⟩
    refine ⟨hx,?_⟩
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [rows,rhs,Matrix.mulVec,Matrix.of_apply,Fin.append_left] using h₁ i
    · intro i
      simp only [rows,rhs,Matrix.mulVec,Matrix.of_apply,Fin.append_right]
      by_cases hi : i ∈ E
      · simp only [if_pos hi,neg_dotProduct,neg_le_neg_iff]
        exact (h₂ i hi).ge
      · simp [hi]

lemma prices_image :
    prices E '' Set.Ici (0 : Fin (m+m) → ℝ) = admissible E := by
  ext l
  constructor
  · rintro ⟨u,hu,rfl⟩ i hi
    simpa only [prices,if_neg hi,sub_zero] using hu (Fin.castAdd m i)
  · intro hl
    obtain ⟨u,hu,he⟩ := SplitMixedInteger.exists_nonnegative_splitMultipliers_sub_eq l
    refine ⟨Fin.append (fun i => if i ∈ E then u (Fin.castAdd m i) else l i)
      (fun i => u (Fin.natAdd m i)), ?_, ?_⟩
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro i
        rw [Pi.zero_apply,Fin.append_left]
        split
        · exact hu _
        · next hi => exact hl i hi
      · intro i
        rw [Pi.zero_apply,Fin.append_right]
        exact hu _
    · funext i
      simp only [prices,Fin.append_left,Fin.append_right]
      by_cases hi : i ∈ E
      · simp only [if_pos hi]; exact congrFun he i
      · simp [hi]

lemma relaxation (c : Fin n → ℝ) (Q : Set (Fin n → ℝ)) (u : Fin (m+m) → ℝ) :
    lagrangian_relaxation_value (rows E A) (rhs E b) c Q u =
      lagrangian_relaxation_value A b c Q (prices E u) := by
  rw [lagrangian_relaxation_value_eq_sSup,lagrangian_relaxation_value_eq_sSup]
  congr 2
  funext x
  have h : u ⬝ᵥ (rhs E b - rows E A *ᵥ x) = prices E u ⬝ᵥ (b - A *ᵥ x) := by
    rw [dotProduct,dotProduct,Fin.sum_univ_add,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [Pi.sub_apply,rows,rhs,Matrix.mulVec,Matrix.of_apply,Fin.append_left,
      Fin.append_right,prices]
    by_cases hi : i ∈ E
    · simp only [if_pos hi,neg_dotProduct]; ring
    · simp [hi]
  rw [h]

/-- Remark 8.6. The mixed system has a minimizing multiplier, unrestricted
on exactly the equality rows. Its value is the convexified primal value. -/
theorem mixed_rows_duality {p r : ℕ} (hp : p ≤ n)
    (A₂ : Matrix (Fin r) (Fin n) ℝ) (b₂ : Fin r → ℝ) (c : Fin n → ℝ)
    (hq : HasSection81RationalPresentation A₂ b₂)
    (hf : (region E A b (mixed_integer_equality_lagrangian_base_set hp A₂ b₂)).Nonempty) :
    let Q := mixed_integer_equality_lagrangian_base_set hp A₂ b₂
    IsLeast (lagrangian_relaxation_value A b c Q '' admissible E)
      (sSup ((fun x => ((c ⬝ᵥ x : ℝ) : EReal)) '' region E A b Q)) := by
  intro Q
  have hfeas : (convex_hull_feasible_set (rows E A) (rhs E b) Q).Nonempty := by
    rw [region_eq]; exact hf
  obtain ⟨he,⟨u,hu,hopt⟩,_⟩ := lagrangian_mixed_integer_optima hp
    (rows E A) (rhs E b) A₂ b₂ c hq hfeas
  rw [← region_eq]
  change IsLeast _ (integer_program_value (rows E A) (rhs E b) c (convexHull ℝ Q))
  rw [← he,← prices_image,Set.image_image]
  simp_rw [← relaxation E A b c Q]
  exact ⟨⟨u,hu,hopt⟩, fun _ h => sInf_le h⟩

end Lagrangian86
