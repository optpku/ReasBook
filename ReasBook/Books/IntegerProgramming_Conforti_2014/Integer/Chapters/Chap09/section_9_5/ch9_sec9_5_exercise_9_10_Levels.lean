/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10

/-! Enumeration for Lenstra's branch step. The two rational endpoints are inputs.
A proof that they are exact extrema is only needed to use the directional width
bound. The coverage result works for any enclosing interval. -/

namespace FlatnessBits.Levels

open scoped Matrix
variable {n : ℕ} {l u : ℚ} {k : ℤ}

def levels (l u : ℚ) : List ℤ :=
  (List.range ((⌊u⌋ - ⌈l⌉ + 1).toNat)).map (fun i : ℕ ↦ ⌈l⌉ + (i : ℤ))

@[simp] theorem mem_levels : k ∈ levels l u ↔ l ≤ (k : ℚ) ∧ (k : ℚ) ≤ u := by
  rw [levels,List.mem_map, ← Int.ceil_le, ← Int.le_floor]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    omega
  · rintro ⟨hl,hu⟩
    refine ⟨(k - ⌈l⌉).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega

theorem nodup (l u : ℚ) : (levels l u).Nodup := by
  unfold levels
  refine List.Nodup.map ?_ List.nodup_range
  intro a b h
  exact Int.ofNat_injective (add_left_cancel h)

@[simp] theorem length_eq (l u : ℚ) : (levels l u).length = (⌊u⌋ - ⌈l⌉ + 1).toNat := by
  simp [levels]

theorem count {B : ℝ} (hw : (u : ℝ) - (l : ℝ) ≤ B) (hb : 0 ≤ B) :
    ((levels l u).length : ℝ) ≤ B + 1 := by
  rw [length_eq]
  by_cases h : 0 ≤ ⌊u⌋ - ⌈l⌉ + 1
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h]
    push_cast
    have hu : (⌊u⌋ : ℝ) ≤ (u : ℝ) := by exact_mod_cast Int.floor_le u
    have hl : (l : ℝ) ≤ (⌈l⌉ : ℝ) := by exact_mod_cast Int.le_ceil l
    linarith
  · rw [show (⌊u⌋ - ⌈l⌉ + 1).toNat = 0 by omega]
    simp
    linarith

private theorem abs_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have h : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  calc
    |q| = |(q.num : ℚ) / q.den| := by rw [Rat.num_div_den]
    _ = |(q.num : ℚ)| / q.den := by rw [abs_div,abs_of_pos (show 0 < (q.den : ℚ) by linarith)]
    _ ≤ |(q.num : ℚ)| := div_le_self (abs_nonneg _) h
    _ = _ := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem size (h : k ∈ levels l u) :
    EncodingSize.integer k ≤ max (EncodingSize.rational l) (EncodingSize.rational u) := by
  obtain ⟨hl,hu⟩ := mem_levels.mp h
  have hq : |(k : ℚ)| ≤ (max l.num.natAbs u.num.natAbs : ℕ) := by
    rw [abs_le]
    constructor
    · have he : |l| ≤ (max l.num.natAbs u.num.natAbs : ℕ) :=
        (abs_num l).trans (by exact_mod_cast (le_max_left l.num.natAbs u.num.natAbs))
      linarith [neg_le_abs l]
    · have he : |u| ≤ (max l.num.natAbs u.num.natAbs : ℕ) :=
        (abs_num u).trans (by exact_mod_cast (le_max_right l.num.natAbs u.num.natAbs))
      linarith [le_abs_self u]
  have hk : k.natAbs ≤ max l.num.natAbs u.num.natAbs := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hq
    exact_mod_cast hq
  simp only [EncodingSize.integer_eq,EncodingSize.rational_eq]
  rcases le_total l.num.natAbs u.num.natAbs with hl | hu
  · rw [max_eq_right hl] at hk
    have := Nat.size_le_size hk
    omega
  · rw [max_eq_left hu] at hk
    have := Nat.size_le_size hk
    omega

theorem payload (l u : ℚ) :
    ((levels l u).flatMap integer).length ≤
      (levels l u).length * (2 * max (EncodingSize.rational l) (EncodingSize.rational u)) := by
  suffices ∀ xs : List ℤ, (∀ k ∈ xs, k ∈ levels l u) →
      (xs.flatMap integer).length ≤
        xs.length * (2 * max (EncodingSize.rational l) (EncodingSize.rational u)) from
    this _ (fun _ h ↦ h)
  intro xs
  induction xs with
  | nil => simp
  | cons k ks ih =>
    intro h
    have hk := size (h k (List.mem_cons_self ..))
    have ht := ih (fun i hi ↦ h i (List.mem_cons_of_mem _ hi))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simp only [integer,List.length_cons,natural_length,EncodingSize.integer_eq] at hk ⊢
    omega

variable {P : Set (Fin n → ℝ)} {d : Fin n → ℤ}

/-- The projection enclosure is a geometric hypothesis, independent of
any particular procedure for computing linear optima. -/
def Encloses (P : Set (Fin n → ℝ)) (d : Fin n → ℤ) (l u : ℚ) : Prop :=
  ∀ x ∈ P, (l : ℝ) ≤ integral_direction_linear_form d x ∧
    integral_direction_linear_form d x ≤ (u : ℝ)

theorem covers (h : Encloses P d l u) (z : Fin n → ℤ) (hz : Int.cast ∘ z ∈ P) :
    d ⬝ᵥ z ∈ levels l u := by
  have he : integral_direction_linear_form d (Int.cast ∘ z) = ((d ⬝ᵥ z : ℤ) : ℝ) := by
    simp [integral_direction_linear_form,dotProduct]
  have hs := h _ hz
  rw [he] at hs
  rw [mem_levels]
  exact_mod_cast hs

theorem feasible_iff (h : Encloses P d l u) :
    contains_integral_point P ↔ ∃ k ∈ levels l u,
      contains_integral_point (P ∩ integer_hyperplane d (k : ℚ)) := by
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := contains_integral_point_iff.mp hx
    refine ⟨_,covers h z hz,contains_integral_point_iff.mpr ⟨z,hz,?_⟩⟩
    rw [mem_linear_hyperplane_iff]
    simp [dotProduct]
  · rintro ⟨_,_,hp⟩
    exact contains_integral_point_mono Set.inter_subset_left hp

theorem flat_count (c : FlatDirectionCertificate P)
    (hl : (l : ℝ) = sInf (integral_direction_linear_form c.1 '' P))
    (hu : (u : ℝ) = sSup (integral_direction_linear_form c.1 '' P)) :
    ((levels l u).length : ℝ) ≤ flat_direction_bound n + 1 := by
  apply count
  · rw [hl,hu]
    exact c.2.2
  · unfold flat_direction_bound
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)


theorem encloses_of_extrema (hc : IsCompact P)
    (hl : (l : ℝ) = sInf (integral_direction_linear_form d '' P))
    (hu : (u : ℝ) = sSup (integral_direction_linear_form d '' P)) :
    Encloses P d l u := by
  have hf : Continuous (integral_direction_linear_form d) := by
    simpa [integral_direction_linear_form,dotProduct] using
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_const.mul (continuous_apply i)))
  intro x hx
  rw [hl,hu]
  have hx' : integral_direction_linear_form d x ∈ integral_direction_linear_form d '' P :=
    ⟨x,hx,rfl⟩
  exact ⟨csInf_le (hc.image hf).bddBelow hx', le_csSup (hc.image hf).bddAbove hx'⟩

theorem branch (hc : IsCompact P) (c : FlatDirectionCertificate P)
    (hl : (l : ℝ) = sInf (integral_direction_linear_form c.1 '' P))
    (hu : (u : ℝ) = sSup (integral_direction_linear_form c.1 '' P)) :
    (contains_integral_point P ↔ ∃ k ∈ levels l u,
      contains_integral_point (P ∩ integer_hyperplane c.1 (k : ℚ))) ∧
    (levels l u).Nodup ∧
    ((levels l u).length : ℝ) ≤ flat_direction_bound n + 1 ∧
    ∀ k ∈ levels l u, EncodingSize.integer k ≤
      max (EncodingSize.rational l) (EncodingSize.rational u) :=
  ⟨feasible_iff (encloses_of_extrema hc hl hu), nodup l u, flat_count c hl hu,
    fun _ hk ↦ size hk⟩

end FlatnessBits.Levels
