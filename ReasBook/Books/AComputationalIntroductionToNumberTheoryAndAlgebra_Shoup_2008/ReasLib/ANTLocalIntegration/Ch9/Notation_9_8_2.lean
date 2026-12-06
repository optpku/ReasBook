/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_8_1

@[expose] public section
namespace AntStatements.Ch9

abbrev RSCountIndex (m : ℕ) := {j : ℕ // 2 ≤ j ∧ j ≤ m}

def sourceRSCountVector {m : ℕ} (ns : SourceRSPath m) (j : RSCountIndex m) : ℕ :=
  sourceRSCount j.val ns

def sourceRSBlockSequence (m : ℕ) (e : RSCountIndex m → ℕ) : List ℕ :=
  ((List.range (m + 1)).reverse.map fun j =>
    List.replicate (if h : 2 ≤ j ∧ j ≤ m then e ⟨j,h⟩ else 0) j).flatten ++ [1]

private theorem count_sourceRSBlockSequence {m : ℕ} (e : RSCountIndex m → ℕ) (q : ℕ) :
    (sourceRSBlockSequence m e).count q =
      if h : 2 ≤ q ∧ q ≤ m then e ⟨q,h⟩ else if q = 1 then 1 else 0 := by
  let multiplicity (j : ℕ) := if h : 2 ≤ j ∧ j ≤ m then e ⟨j,h⟩ else 0
  have count_sum (l : List ℕ) (h : l.Nodup) :
      (l.map (fun j => if j = q then multiplicity q else 0)).sum =
        if q ∈ l then multiplicity q else 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.sum_cons, ih h.2]
      by_cases ha : a = q
      · subst a
        simp [h.1]
      · simp [ha, Ne.symm ha]
  change (((List.range (m + 1)).reverse.map (fun j => List.replicate (multiplicity j) j)).flatten ++ [1]).count q = _
  rw [List.count_append, List.count_flatten, List.map_map]
  have contribution (j : ℕ) :
      (List.replicate (multiplicity j) j).count q = if j = q then multiplicity q else 0 := by
    by_cases h : j = q
    · subst j; simp
    · simp [List.count_replicate, h]
  change (((List.range (m + 1)).reverse.map fun j =>
    (List.replicate (multiplicity j) j).count q).sum) + [1].count q = _
  simp_rw [contribution]
  rw [count_sum _ (List.nodup_reverse.mpr List.nodup_range)]
  simp only [List.mem_reverse, List.mem_range]
  by_cases hq : 2 ≤ q ∧ q ≤ m
  · have hb : q < m + 1 := by omega
    have hn : q ≠ 1 := by omega
    simp [hb, Ne.symm hn, multiplicity, hq]
  · by_cases h : q = 1
    · simp [multiplicity, h]
    · simp [multiplicity, hq, h, Ne.symm h]

private theorem sourceRSBlockSequence_sorted {m : ℕ} (e : RSCountIndex m → ℕ) :
    (sourceRSBlockSequence m e).Pairwise (· ≥ ·) := by
  let mult (j : ℕ) := if h : 2 ≤ j ∧ j ≤ m then e ⟨j,h⟩ else 0
  change (((List.range (m + 1)).reverse.flatMap (fun j => List.replicate (mult j) j)) ++ [1]).Pairwise (· ≥ ·)
  rw [List.pairwise_append, List.pairwise_flatMap]
  refine ⟨⟨by simp, ?_⟩, by simp, ?_⟩
  · refine (List.pairwise_reverse.mpr List.pairwise_le_range).imp ?_
    intro a b hab x hx y hy
    obtain rfl := (List.mem_replicate.mp hx).2
    obtain rfl := (List.mem_replicate.mp hy).2
    exact hab
  · intro a ha b hb
    obtain rfl : b = 1 := by simpa using hb
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ha
    obtain ⟨hne, hb⟩ := List.mem_replicate.mp hj
    subst a
    by_cases h : 2 ≤ j ∧ j ≤ m
    · exact le_trans (by decide) h.1
    · exact (hne (dif_neg h)).elim

theorem sourceRS_counts_determine_sequence {m : ℕ} (ns : SourceRSPath m) :
    sourceRSBlockSequence m (sourceRSCountVector ns) = ns.val := by
  have sorted := (sourceRSValid_iff_sorted _ _).1 ns.property
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (sourceRSBlockSequence_sorted _) sorted.1
  apply List.perm_iff_count.mpr
  intro q
  rw [count_sourceRSBlockSequence]
  by_cases h : 2 ≤ q ∧ q ≤ m
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    by_cases hq : q = 1
    · simpa [hq] using sorted.2.2.symm
    · have hnot : q ∉ ns.val := by
        intro hp
        have := sorted.2.1 q hp
        apply h
        omega
      simp [hq, List.count_eq_zero.mpr hnot]

theorem sourceRS_count_vector_injective (m : ℕ) :
    Function.Injective (fun ns : SourceRSPath m => sourceRSCountVector ns) := by
  intro a b h
  change sourceRSCountVector a = sourceRSCountVector b at h
  apply Subtype.ext
  rw [← sourceRS_counts_determine_sequence a, ← sourceRS_counts_determine_sequence b, h]

theorem sourceRSBlockSequence_count {m : ℕ} (e : RSCountIndex m → ℕ) (j : RSCountIndex m) :
    (sourceRSBlockSequence m e).count j.val = e j := by
  rw [count_sourceRSBlockSequence, dif_pos j.property]

end AntStatements.Ch9
