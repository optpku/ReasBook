/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_6.ch1_sec1_6_definition_1_44

/-! Exercise 1.2. For sorted demands, the breakpoint is the last index whose
suffix cost covers h. One backwards scan accumulates those costs. The relaxed
objective decreases up to that breakpoint and increases afterwards (weakly).
For the ILP, round demands first. For the MILP, compare two adjacent integers. -/

open Finset OrderedCover
open scoped IntegerVectorNotation MixedIntegerNotation

noncomputable section
namespace Exercise1_2
variable {n : ℕ}

def residual (b : Fin n → ℝ) (y : ℝ) (i : Fin n) := max (b i - y) 0

def value (h : ℝ) (b c : Fin n → ℝ) (y : ℝ) :=
  h*y + ∑ i, c i * residual b y i

def heavy (h : ℝ) (c : Fin n → ℝ) :=
  univ.filter fun i => h ≤ ∑ j ∈ Ici i, c j

def pivot (h : ℝ) (b c : Fin n → ℝ) :=
  if H : (heavy h c).Nonempty then b ((heavy h c).max' H) else 0

variable {h : ℝ} {b c : Fin n → ℝ}

lemma pivot_nonneg (hb : 0 ≤ b) : 0 ≤ pivot h b c := by
  unfold pivot
  split
  · exact hb _
  · exact le_rfl

lemma lower_sum (hs : Monotone b) (hc : 0 ≤ c) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ pivot h b c) :
    value h b c v ≤ value h b c u := by
  by_cases H : (heavy h c).Nonempty
  · let k := (heavy h c).max' H
    have hk : h ≤ ∑ i ∈ Ici k, c i :=
      (mem_filter.mp ((heavy h c).max'_mem H)).2
    have hvk : v ≤ b k := by simpa [pivot, H, k] using hv
    have bound : h*(v-u) ≤ ∑ i, (c i * residual b u i - c i * residual b v i) := by
      calc
        _ ≤ (∑ i ∈ Ici k, c i) * (v-u) :=
          mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr huv)
        _ = ∑ i ∈ Ici k, (c i * residual b u i - c i * residual b v i) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro i hi
          have hi' := hvk.trans (hs (mem_Ici.mp hi))
          rw [residual, residual, max_eq_left (sub_nonneg.mpr (huv.trans hi')),
            max_eq_left (sub_nonneg.mpr hi')]
          ring
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intro i _ _
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
            (max_le_max (sub_le_sub_left huv _) le_rfl) (hc i))
    rw [sum_sub_distrib] at bound
    unfold value
    linarith
  · rw [pivot, dif_neg H] at hv
    rw [show u = v by linarith]

lemma upper_sum (hs : Monotone b) (hc : 0 ≤ c) (hh : 0 ≤ h) {u v : ℝ}
    (hu : pivot h b c ≤ u) (huv : u ≤ v) :
    value h b c u ≤ value h b c v := by
  let A := univ.filter fun i => u < b i
  have small : ∑ i ∈ A, c i ≤ h := by
    by_cases H : A.Nonempty
    · let k := A.min' H
      have hA : A ⊆ Ici k := fun i hi => mem_Ici.mpr (A.min'_le i hi)
      refine (sum_le_sum_of_subset_of_nonneg hA (fun i _ _ => hc i)).trans ?_
      by_contra! hgt
      have hk : k ∈ heavy h c := mem_filter.mpr ⟨mem_univ _, hgt.le⟩
      have H' : (heavy h c).Nonempty := ⟨k, hk⟩
      have hku : b k ≤ u := by
        rw [pivot, dif_pos H'] at hu
        exact (hs ((heavy h c).le_max' k hk)).trans hu
      exact (mem_filter.mp (A.min'_mem H)).2.not_ge hku
    · simpa [not_nonempty_iff_eq_empty.mp H] using hh
  have bound : ∑ i, (c i * residual b u i - c i * residual b v i) ≤ h*(v-u) := by
    calc
      _ = ∑ i ∈ A, (c i * residual b u i - c i * residual b v i) := by
        symm
        apply sum_subset (subset_univ _)
        intro i hi hnot
        have hi' : b i ≤ u := le_of_not_gt fun lt => hnot (mem_filter.mpr ⟨hi, lt⟩)
        simp [residual, max_eq_right (sub_nonpos.mpr hi'),
          max_eq_right (sub_nonpos.mpr (hi'.trans huv))]
      _ ≤ (∑ i ∈ A, c i) * (v-u) := by
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (hc i)
        have hi' : u < b i := (mem_filter.mp hi).2
        rw [residual, residual, max_eq_left (sub_nonneg.mpr hi'.le)]
        linarith [le_max_left (b i - v) (0:ℝ)]
      _ ≤ _ := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr huv)
  rw [sum_sub_distrib] at bound
  unfold value
  linarith

lemma pivot_min (hs : Monotone b) (hc : 0 ≤ c) (hh : 0 ≤ h) {y : ℝ} (hy : 0 ≤ y) :
    value h b c (pivot h b c) ≤ value h b c y := by
  rcases le_total y (pivot h b c) with h'|h'
  · exact lower_sum hs hc hy h' le_rfl
  · exact upper_sum hs hc hh le_rfl h'

lemma cover (b : Fin n → ℝ) (y : ℝ) :
    0 ≤ residual b y ∧ ∀ i, b i ≤ y + residual b y i := by
  refine ⟨fun i => le_max_right _ _, fun i => ?_⟩
  unfold residual
  linarith [le_max_left (b i - y) (0:ℝ)]

lemma residual_min (hc : 0 ≤ c) {x : Fin n → ℝ} {y : ℝ} (hx : 0 ≤ x)
    (hf : ∀ i, b i ≤ y + x i) :
    value h b c y ≤ h*y + ∑ i, c i * x i := by
  refine add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (max_le ?_ (hx i)) (hc i))
  linarith [hf i]

/-- Use exactly the feasible sets and objective of Definition 1.44. -/
def Solves (h : ℝ) (b c : Fin n → ℝ) (S : Set (MixedRealPoint 1 n))
    (y : ℝ) (x : Fin n → ℝ) : Prop :=
  point y x ∈ S ∧ IsMinOn (objectiveValue h b c) S (point y x)

theorem lp (hs : Monotone b) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    Solves h b c (lpFeasibleSet h b c) (pivot h b c) (residual b (pivot h b c)) := by
  refine ⟨(point_mem_lpFeasibleSet_iff ..).mpr ⟨pivot_nonneg hb, cover ..⟩, ?_⟩
  intro p hp
  rw [← point_eta p] at hp ⊢
  obtain ⟨hy, hx, hf⟩ := (point_mem_lpFeasibleSet_iff ..).mp hp
  simp only [Set.mem_setOf_eq, objectiveValue_point_def]
  exact (pivot_min hs hc hh hy).trans (residual_min hc hx hf)

def rounded (b : Fin n → ℝ) (i : Fin n) : ℝ := ⌈b i⌉

theorem ilp (hs : Monotone b) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    Solves h b c (ilpFeasibleSet h b c) (pivot h (rounded b) c)
      (residual (rounded b) (pivot h (rounded b) c)) := by
  have hb' : b ≤ rounded b := fun i => Int.le_ceil _
  have hs' : Monotone (rounded b) := fun i j hij => Int.cast_le.mpr (Int.ceil_mono (hs hij))
  have hy : ∃ z : ℤ, pivot h (rounded b) c = z := by
    unfold pivot
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, by simp⟩
  obtain ⟨hx, hf⟩ := cover (rounded b) (pivot h (rounded b) c)
  refine ⟨(point_mem_ilpFeasibleSet_iff ..).mpr
    ⟨pivot_nonneg (hb.trans hb'), hx, hy, ?_, fun i => (hb' i).trans (hf i)⟩, ?_⟩
  · apply mem_integerVectors_iff_forall.mpr
    intro i
    obtain ⟨z, hz⟩ := hy
    exact ⟨max (⌈b i⌉ - z) 0, by simp [residual, rounded, hz]⟩
  · intro p hp
    rw [← point_eta p] at hp ⊢
    obtain ⟨hu, hw, ⟨z, hz⟩, hi, ha⟩ := (point_mem_ilpFeasibleSet_iff ..).mp hp
    simp only [Set.mem_setOf_eq, objectiveValue_point_def]
    refine (pivot_min hs' hc hh hu).trans (residual_min hc hw ?_)
    intro i
    obtain ⟨j, hj⟩ := mem_integerVectors_iff_forall.mp hi i
    have hle := ha i
    rw [hz, ← hj, ← Int.cast_add] at hle ⊢
    exact Int.cast_le.mpr (Int.ceil_le.mpr hle)

def candidate (h : ℝ) (b c : Fin n → ℝ) : ℤ :=
  let t := pivot h b c
  if value h b c ⌊t⌋ ≤ value h b c ⌈t⌉ then ⌊t⌋ else ⌈t⌉

theorem milp (hs : Monotone b) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    Solves h b c (milpFeasibleSet h b c) (candidate h b c)
      (residual b (candidate h b c)) := by
  let t := pivot h b c
  have ht : 0 ≤ t := pivot_nonneg hb
  have hl : (0:ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.floor_nonneg.mpr ht
  have hu : (0:ℝ) ≤ ⌈t⌉ := ht.trans (Int.le_ceil t)
  obtain ⟨hx, hf⟩ := cover b (candidate h b c)
  refine ⟨(point_mem_milpFeasibleSet_iff ..).mpr ⟨?_, hx, ⟨_, rfl⟩, hf⟩, ?_⟩
  · unfold candidate
    dsimp only
    split
    · exact hl
    · exact hu
  · intro p hp
    rw [← point_eta p] at hp ⊢
    obtain ⟨hy, hw, ⟨z, hz⟩, ha⟩ := (point_mem_milpFeasibleSet_iff ..).mp hp
    simp only [Set.mem_setOf_eq, objectiveValue_point_def]
    refine le_trans ?_ (residual_min (h := h) hc hw ha)
    change value h b c (candidate h b c) ≤ value h b c (p.1 0)
    have bounds : value h b c (candidate h b c) ≤ value h b c ⌊t⌋ ∧
        value h b c (candidate h b c) ≤ value h b c ⌈t⌉ := by
      unfold candidate
      dsimp only
      split
      · exact ⟨le_rfl, by assumption⟩
      · exact ⟨le_of_not_ge (by assumption), le_rfl⟩
    rw [hz] at hy ⊢
    rcases le_total (z : ℝ) t with h'|h'
    · exact bounds.1.trans (lower_sum hs hc hy (Int.cast_le.mpr (Int.le_floor.mpr h'))
        (Int.floor_le t))
    · exact bounds.2.trans (upper_sum hs hc hh (Int.le_ceil t)
        (Int.cast_le.mpr (Int.ceil_le.mpr h')))

/-- A single right-to-left pass. The cost sum and the first qualifying
index seen from the right are shared by all three variants. -/
def scan (h : ℝ) (c : Fin n → ℝ) : List (Fin n) → ℝ × Option (Fin n)
  | [] => (0, none)
  | i :: l =>
    let p := scan h c l
    let s := c i + p.1
    (s, match p.2 with
        | some k => some k
        | none => if h ≤ s then some i else none)

private lemma scan_spec (h : ℝ) (c : Fin n → ℝ) (l : List (Fin n))
    (hs : l.Pairwise (· < ·)) (hu : ∀ i ∈ l, ∀ j, i ≤ j → j ∈ l) :
    (scan h c l).1 = ∑ j ∈ l.toFinset, c j ∧
    match (scan h c l).2 with
    | none => ∀ j ∈ l, j ∉ heavy h c
    | some k => k ∈ l ∧ k ∈ heavy h c ∧ ∀ j ∈ l, j ∈ heavy h c → j ≤ k := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hs
    have hnot : i ∉ l := fun hi => lt_irrefl i (hlt i hi)
    have tail : ∀ j ∈ l, ∀ k, j ≤ k → k ∈ l := by
      intro j hj k hk
      exact (List.mem_cons.mp (hu j (List.mem_cons_of_mem _ hj) k hk)).resolve_left
        (lt_of_lt_of_le (hlt j hj) hk).ne'
    obtain ⟨sum, spec⟩ := ih hs tail
    have he : (i::l).toFinset = Ici i := by
      ext j
      rw [List.mem_toFinset, mem_Ici]
      constructor
      · intro hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact le_rfl
        · exact (hlt _ hj).le
      · exact hu _ (by simp) j
    have pred : i ∈ heavy h c ↔ h ≤ c i + (scan h c l).1 := by
      simp [heavy, ← he, sum, sum_insert, hnot]
    refine ⟨by simp [scan, sum, sum_insert, hnot], ?_⟩
    simp only [scan]
    cases e : (scan h c l).2 with
    | none =>
      rw [e] at spec
      dsimp only
      by_cases hyes : h ≤ c i + (scan h c l).1
      · rw [if_pos hyes]
        refine ⟨by simp, pred.mpr hyes, ?_⟩
        intro j hj hj'
        rcases List.mem_cons.mp hj with rfl|hj
        · exact le_rfl
        · exact (spec j hj hj').elim
      · rw [if_neg hyes]
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact fun ht => hyes (pred.mp ht)
        · exact spec j hj
    | some k =>
      rw [e] at spec
      obtain ⟨hk, hkh, hm⟩ := spec
      refine ⟨List.mem_cons_of_mem _ hk, hkh, ?_⟩
      intro j hj hj'
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (hlt k hk).le
      · exact hm j hj hj'

theorem scan_pivot (h : ℝ) (b c : Fin n → ℝ) :
    ((scan h c (List.finRange n)).2.map b).getD 0 = pivot h b c := by
  have spec := (scan_spec h c (List.finRange n) (List.pairwise_lt_finRange n)
    (fun _ _ j _ => List.mem_finRange j)).2
  cases e : (scan h c (List.finRange n)).2 with
  | none =>
    rw [e] at spec
    have hn : ¬(heavy h c).Nonempty := fun ⟨j,hj⟩ => spec j (List.mem_finRange j) hj
    simp [pivot, hn]
  | some k =>
    rw [e] at spec
    obtain ⟨_,hk,hm⟩ := spec
    have hne : (heavy h c).Nonempty := ⟨k,hk⟩
    have he := ((heavy h c).max'_eq_iff hne k).mpr
      ⟨hk, fun j hj => hm j (List.mem_finRange j) hj⟩
    simp [pivot, hne, he]

/-- Original hypotheses for the n positive case. No positivity of the
costs or distinctness of demands is needed. -/
theorem exercise_1_2 (hn : 0 < n) (hs : Monotone b) (hb : 0 ≤ b)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ h) :
    Solves h b c (lpFeasibleSet h b c) (pivot h b c) (residual b (pivot h b c)) ∧
    Solves h b c (ilpFeasibleSet h b c) (pivot h (rounded b) c)
      (residual (rounded b) (pivot h (rounded b) c)) ∧
    Solves h b c (milpFeasibleSet h b c) (candidate h b c)
      (residual b (candidate h b c)) := by
  have hh := (hc ⟨0,hn⟩).1.trans (hc ⟨0,hn⟩).2
  have hc' : 0 ≤ c := fun i => (hc i).1
  exact ⟨lp hs hb hc' hh, ilp hs hb hc' hh, milp hs hb hc' hh⟩


/-- If zero demands means n = 0, the per-index hypotheses no longer
force h ≥ 0. Negative h then makes even the all-integer model unbounded
below. For h ≥ 0 the preceding lp/ilp/milp formulas already apply. -/
theorem empty_unbounded (h : ℝ) (hh : h < 0) (b c : Fin 0 → ℝ) (r : ℝ) :
    ∃ p, p ∈ ilpFeasibleSet h b c ∧ p ∈ lpFeasibleSet h b c ∧
      p ∈ milpFeasibleSet h b c ∧ objectiveValue h b c p < r := by
  obtain ⟨k, hk⟩ := exists_nat_gt (r/h)
  have hf : ∀ i, b i ≤ (k:ℝ) + (0 : Fin 0 → ℝ) i := fun i => i.elim0
  have hi : ∃ z : ℤ, (k:ℝ) = z := ⟨k, by simp⟩
  have hz : (0 : Fin 0 → ℝ) ∈ ℤ^0 := mem_integerVectors_iff_forall.mpr fun i => i.elim0
  refine ⟨point k 0, (point_mem_ilpFeasibleSet_iff ..).mpr
    ⟨by positivity, le_rfl, hi, hz, hf⟩, (point_mem_lpFeasibleSet_iff ..).mpr
    ⟨by positivity, le_rfl, hf⟩, (point_mem_milpFeasibleSet_iff ..).mpr
    ⟨by positivity, le_rfl, hi, hf⟩, ?_⟩
  simpa [objectiveValue_point_def, mul_comm] using (div_lt_iff_of_neg hh).mp hk

end Exercise1_2
end
