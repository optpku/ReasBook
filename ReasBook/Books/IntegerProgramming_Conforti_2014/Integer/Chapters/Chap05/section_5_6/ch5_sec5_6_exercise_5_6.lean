/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_1.ch4_sec4_1_theorem_4_3
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_1_5.ch5_sec5_1_5_definition_5_1_5_extra_1

open scoped IntegerVectorNotation Matrix

-- Semantic recall note: the mixed-space owner layer is already established in Chapter 4 via
-- `MixedRealPoint`, `mixed_integer_points`, and `mixed_linear_objective`, and the MIR owner is
-- already established in Chapter 5.1.5. This file therefore keeps only the source-facing
-- Exercise 5.6 set and reuses those canonical owners directly.

section Exercise56

variable {n p : ℕ}

/-- The mixed-integer set
`S = {(x, y) ∈ ℤ^n × ℝ^p | c x + g y ≤ b + α x_k, c x + g y ≤ b + β (1 - x_k)}`
from Exercise 5.6, embedded in `ℝ^n × ℝ^p`. -/
def exercise_5_6_set
    (c : Fin n → ℝ)
    (g : Fin p → ℝ)
    (b alpha beta : ℝ)
    (k : Fin n) : Set (MixedRealPoint n p) :=
  mixed_integer_points
    {xy | mixed_linear_objective c g xy ≤ b + alpha * xy.1 k ∧
      mixed_linear_objective c g xy ≤ b + beta * (1 - xy.1 k)}

/-- Membership in `exercise_5_6_set c g b alpha beta k` unfolds to integrality of the `x`
coordinates and the two defining linear inequalities. -/
theorem mem_exercise_5_6_set_iff
    (c : Fin n → ℝ)
    (g : Fin p → ℝ)
    (b alpha beta : ℝ)
    (k : Fin n)
    (xy : MixedRealPoint n p) :
    xy ∈ exercise_5_6_set c g b alpha beta k ↔
      xy.1 ∈ ℤ^n ∧
        mixed_linear_objective c g xy ≤ b + alpha * xy.1 k ∧
          mixed_linear_objective c g xy ≤ b + beta * (1 - xy.1 k) := by
  rw [exercise_5_6_set, mem_mixed_integer_points_iff, mem_mixed_integer_lattice_iff]
  simp [and_assoc, and_comm]

/-- The canonical flattened image of `exercise_5_6_set c g b alpha beta k` in `ℝ^(n + p)`,
used by the MIR owner `is_mixed_integer_rounding_inequality`. -/
def exercise_5_6_flat_set
    (c : Fin n → ℝ)
    (g : Fin p → ℝ)
    (b alpha beta : ℝ)
    (k : Fin n) : Set (Fin (n + p) → ℝ) :=
  (Fin.appendEquiv n p) '' exercise_5_6_set c g b alpha beta k

/-- Membership in `exercise_5_6_flat_set c g b alpha beta k` is equivalent to membership of the
unflattened point in the source-facing mixed-space set from Exercise 5.6. -/
theorem mem_exercise_5_6_flat_set_iff
    (c : Fin n → ℝ)
    (g : Fin p → ℝ)
    (b alpha beta : ℝ)
    (k : Fin n)
    (u : Fin (n + p) → ℝ) :
    u ∈ exercise_5_6_flat_set c g b alpha beta k ↔
      (Fin.appendEquiv n p).symm u ∈ exercise_5_6_set c g b alpha beta k := by
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    simpa using hxy
  · intro hu
    refine ⟨(Fin.appendEquiv n p).symm u, hu, ?_⟩
    simpa using (Fin.appendEquiv n p).apply_symm_apply u

/-- Helper for Exercise 5.6: evaluating the flattened objective `Fin.append c g` on the
flattening of a mixed point recovers the source-facing mixed linear objective. -/
lemma exercise_5_6_flat_objective_eq_mixed_linear_objective
    (c : Fin n → ℝ)
    (g : Fin p → ℝ)
    (xy : MixedRealPoint n p) :
    (Fin.append c g) ⬝ᵥ Fin.appendEquiv n p xy = mixed_linear_objective c g xy := by
  -- Flattening concatenates the integer and continuous blocks, so the dot product splits.
  simp [mixed_linear_objective_def, dotProduct, Fin.appendEquiv, Fin.append, Fin.sum_univ_add]

/-- Helper for Exercise 5.6: an integer-valued real lies either at or below `0`, or at least at
`1`. -/
lemma realInt_nonpos_or_one_le
    {r : ℝ}
    (hr : r ∈ Set.range (Int.cast : ℤ → ℝ)) :
    r ≤ 0 ∨ 1 ≤ r := by
  rcases hr with ⟨z, rfl⟩
  by_cases hz : z ≤ 0
  · -- Nonpositive integers stay nonpositive after coercion to `ℝ`.
    left
    exact_mod_cast hz
  · -- Any integer that is not `≤ 0` is at least `1`.
    right
    have hz' : 1 ≤ z := by
      omega
    exact_mod_cast hz'

/-- Helper for Exercise 5.6: every point of `exercise_5_6_set c g b alpha beta k` satisfies the
base inequality `c x + g y ≤ b` once the distinguished coordinate is integral. -/
lemma exercise_5_6_cut_valid_on_set
    (c : Fin n → ℝ)
    (g : Fin p → ℝ)
    (b alpha beta : ℝ)
    (k : Fin n)
    (halpha : 0 < alpha)
    (hbeta : 0 < beta)
    {xy : MixedRealPoint n p}
    (hxy : xy ∈ exercise_5_6_set c g b alpha beta k) :
    mixed_linear_objective c g xy ≤ b := by
  rcases (mem_exercise_5_6_set_iff c g b alpha beta k xy).mp hxy with
    ⟨hxInt, hleft, hright⟩
  rw [mem_integerVectors_iff_forall] at hxInt
  have hkInt : xy.1 k ∈ Set.range (Int.cast : ℤ → ℝ) := hxInt k
  rcases realInt_nonpos_or_one_le hkInt with hnonpos | hone
  · -- If `x_k ≤ 0`, the first branch inequality already dominates `b`.
    have halpha_term : alpha * xy.1 k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos halpha.le hnonpos
    linarith
  · -- If `1 ≤ x_k`, then `1 - x_k ≤ 0`, so the second branch inequality dominates `b`.
    have hone_minus : 1 - xy.1 k ≤ 0 := by
      linarith
    have hbeta_term : beta * (1 - xy.1 k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hbeta.le hone_minus
    linarith

/-- Helper for Exercise 5.6: the flattened inequality `(Fin.append c g) ⬝ᵥ u ≤ b` is valid on
the canonical flat image of the Exercise 5.6 mixed set. -/
lemma exercise_5_6_cut_valid_on_flat_set
    (c : Fin n → ℝ)
    (g : Fin p → ℝ)
    (b alpha beta : ℝ)
    (k : Fin n)
    (halpha : 0 < alpha)
    (hbeta : 0 < beta)
    {u : Fin (n + p) → ℝ}
    (hu : u ∈ exercise_5_6_flat_set c g b alpha beta k) :
    (Fin.append c g) ⬝ᵥ u ≤ b := by
  have hsource :
      mixed_linear_objective c g ((Fin.appendEquiv n p).symm u) ≤ b :=
    exercise_5_6_cut_valid_on_set c g b alpha beta k halpha hbeta <|
      (mem_exercise_5_6_flat_set_iff c g b alpha beta k u).mp hu
  have hrewrite :
      (Fin.append c g) ⬝ᵥ u =
        mixed_linear_objective c g ((Fin.appendEquiv n p).symm u) := by
    -- Rewrite the flat objective through the canonical unflattening map once.
    calc
      (Fin.append c g) ⬝ᵥ u =
          (Fin.append c g) ⬝ᵥ Fin.appendEquiv n p ((Fin.appendEquiv n p).symm u) := by
            rw [(Fin.appendEquiv n p).apply_symm_apply u]
      _ = mixed_linear_objective c g ((Fin.appendEquiv n p).symm u) :=
            exercise_5_6_flat_objective_eq_mixed_linear_objective
              c g ((Fin.appendEquiv n p).symm u)
  rw [hrewrite]
  exact hsource

/-- The two original rows, before imposing any integrality. -/
def exercise_5_6_relaxation (c : Fin n → ℝ) (g : Fin p → ℝ) (b α β : ℝ) (k : Fin n) :
    Set (Fin (n+p) → ℝ) :=
  {z | Fin.append c g ⬝ᵥ z ≤ b + α * z (Fin.castAdd p k) ∧
       Fin.append c g ⬝ᵥ z ≤ b + β * (1 - z (Fin.castAdd p k))}

lemma exercise_5_6_relaxation_iff (c : Fin n → ℝ) (g : Fin p → ℝ) (b α β : ℝ)
    (k : Fin n) (xy : MixedRealPoint n p) :
    Fin.appendEquiv n p xy ∈ exercise_5_6_relaxation c g b α β k ↔
      mixed_linear_objective c g xy ≤ b + α*xy.1 k ∧
      mixed_linear_objective c g xy ≤ b + β*(1-xy.1 k) := by
  simp only [exercise_5_6_relaxation,Set.mem_setOf_eq,
    exercise_5_6_flat_objective_eq_mixed_linear_objective]
  simp [Fin.appendEquiv]

/-- Equations (5.15) and (5.16). The first row supplies the nonnegative
slack, the second one the upper bound. The rounded inequality, multiplied
by the positive number α, is exactly the desired row. -/
theorem exercise_5_6_aggregation {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (w b z : ℝ) :
    let u := (b + α*z - w)/(α+β)
    let f := β/(α+β)
    0 < f ∧ f < 1 ∧ (0 ≤ u ↔ w ≤ b + α*z) ∧
      (z-u ≤ f ↔ w ≤ b + β*(1-z)) ∧
      α * (z-u/(1-Int.fract f) - (⌊f⌋ : ℝ)) = w-b := by
  have h := add_pos ha hb
  have pos := div_pos hb h
  have lt := (div_lt_one h).mpr (show β < α+β by linarith)
  dsimp only
  refine ⟨pos,lt,?_,?_,?_⟩
  · rw [le_div_iff₀ h]; constructor <;> intro p <;> linarith
  · rw [sub_le_comm,sub_div' h.ne',div_le_div_iff_of_pos_right h]
    constructor <;> intro p <;> linarith
  · rw [Int.fract_eq_self.mpr ⟨pos.le,lt⟩,Int.floor_eq_zero_iff.mpr ⟨pos.le,lt⟩,
      show 1-β/(α+β) = α/(α+β) by field_simp; ring]
    push_cast
    field_simp
    ring

/-- The MIR owner fixes the normalization of (5.16). We exhibit this
normalized cut on the LP relaxation and its exact unscaled halfspace. -/
theorem exercise_5_6_cut_is_mixed_integer_rounding
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b α β : ℝ) (k : Fin n)
    (ha : 0 < α) (hb : 0 < β) :
    is_mixed_integer_rounding_inequality (Set.range (Fin.castAdd p))
      (exercise_5_6_relaxation c g b α β k)
      (fun i => Fin.append c g i / α) (b/α) ∧
    ∀ xy : MixedRealPoint n p,
      (fun i => Fin.append c g i / α) ⬝ᵥ Fin.appendEquiv n p xy ≤ b/α ↔
        mixed_linear_objective c g xy ≤ b := by
  let j := Fin.castAdd p k
  let π : Fin (n+p) → ℤ := fun i => if j = i then 1 else 0
  let e := fun i => (π i : ℝ)
  let C := (α+β)⁻¹ • (Fin.append c g - α • e)
  have hp := add_pos ha hb
  have pos := div_pos hb hp
  have lt := (div_lt_one hp).mpr (show β < α+β by linarith)
  have hfrac : 1 - Int.fract (β/(α+β)) = α/(α+β) := by
    rw [Int.fract_eq_self.mpr ⟨pos.le,lt⟩]
    field_simp
    ring
  have dot (x : Fin (n+p) → ℝ) : e ⬝ᵥ x = x j := by simp [e,π,dotProduct]
  have slack (x : Fin (n+p) → ℝ) :
      b/(α+β) - C ⬝ᵥ x = (b + α*x j - Fin.append c g ⬝ᵥ x)/(α+β) := by
    unfold C
    rw [smul_dotProduct,sub_dotProduct,smul_dotProduct,dot]
    simp only [smul_eq_mul]
    ring
  constructor
  · refine ⟨π,C,b/(α+β),β/(α+β),?_,?_,?_,?_,?_⟩
    · intro i hi
      exact if_neg (fun h => hi ⟨k,h⟩)
    · intro x hx
      change e ⬝ᵥ x - (b/(α+β)- C ⬝ᵥ x) ≤ _
      rw [dot,slack]
      exact (exercise_5_6_aggregation ha hb _ _ _).2.2.2.1.mpr hx.2
    · intro x hx
      rw [← sub_nonneg,slack]
      exact (exercise_5_6_aggregation ha hb _ _ _).2.2.1.mpr hx.1
    · ext i
      rw [hfrac]
      change _ = e i + C i / _
      simp only [C,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      field_simp
      ring
    · rw [hfrac,Int.floor_eq_zero_iff.mpr ⟨pos.le,lt⟩]
      push_cast
      field_simp
      ring
  intro xy
  rw [← exercise_5_6_flat_objective_eq_mixed_linear_objective c g xy,
    ← div_le_div_iff_of_pos_right ha (a := Fin.append c g ⬝ᵥ _) (b := b)]
  simp only [dotProduct,Finset.sum_div,div_mul_eq_mul_div]

end Exercise56

/-- On S the original row is a positive multiple of the explicit normalized
MIR inequality obtained on its two-row continuous relaxation. -/
theorem exercise_5_6 {n p : ℕ}
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b α β : ℝ) (k : Fin n)
    (ha : 0 < α) (hb : 0 < β) :
    ∃ a : Fin (n+p) → ℝ, ∃ δ : ℝ,
      is_mixed_integer_rounding_inequality (Set.range (Fin.castAdd p))
        (exercise_5_6_relaxation c g b α β k) a δ ∧
      is_mixed_integer_rounding_inequality (Set.range (Fin.castAdd p))
        (exercise_5_6_flat_set c g b α β k) a δ ∧
      α • a = Fin.append c g ∧ α * δ = b := by
  have cut := (exercise_5_6_cut_is_mixed_integer_rounding c g b α β k ha hb).1
  refine ⟨_,_,cut,?_,?_,mul_div_cancel₀ b ha.ne'⟩
  · have sub : exercise_5_6_flat_set c g b α β k ⊆ exercise_5_6_relaxation c g b α β k := by
      rintro _ ⟨xy,hxy,rfl⟩
      exact (exercise_5_6_relaxation_iff _ _ _ _ _ _ _).mpr
        ((mem_exercise_5_6_set_iff _ _ _ _ _ _ _).mp hxy).2
    obtain ⟨π,d,γ,f,supp,h1,h2,h3,h4⟩ := cut
    exact ⟨π,d,γ,f,supp,fun x hx => h1 x (sub hx),fun x hx => h2 x (sub hx),h3,h4⟩
  ext i
  exact mul_div_cancel₀ _ ha.ne'
