/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_14.ch3_sec3_14_theorem_3_44
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_30

namespace Exercise331

variable {d : ℕ} {ι : Type*} (C : ι → Set (Fin d → ℝ))

/-- If every one-index deletion left a point, those points would have
to be distinct: the point for i lies outside C i and in every other set.
A Radon point then belongs to every C i, a contradiction. -/
theorem erase_one [DecidableEq ι] (s : Finset ι) (hsize : d + 2 ≤ s.card)
    (hc : ∀ i ∈ s, Convex ℝ (C i)) (he : (⋂ i ∈ s, C i) = ∅) :
    ∃ i ∈ s, (⋂ j ∈ s.erase i, C j) = ∅ := by
  classical
  by_contra h
  have hn (i : s) : (⋂ j ∈ s.erase i.val, C j).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hz => h ⟨i,i.property,hz⟩
  choose x hx using hn
  have hother (i : s) (j : ι) (hj : j ∈ s) (hne : j ≠ i.val) : x i ∈ C j :=
    Set.mem_iInter₂.mp (hx i) j (Finset.mem_erase.mpr ⟨hne,hj⟩)
  have hout (i : s) : x i ∉ C i := by
    intro hi
    apply Set.notMem_empty (x i)
    rw [← he]
    exact Set.mem_iInter₂.mpr fun j hj => by
      by_cases hji : j = i.val
      · exact hji.symm ▸ hi
      · exact hother i j hj hji
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    apply hout i
    rw [hij]
    exact hother j i i.property (fun e => hne (Subtype.ext e))
  have hcard : (d : ℕ∞) + 2 ≤ (Set.range x).encard := by
    apply le_trans _ hinj.encard_range
    simp only [ENat.card_eq_coe_fintype_card,Fintype.card_coe]
    exact_mod_cast hsize
  obtain ⟨z,hz⟩ := Exercise330.after_deletion (Set.range x) hcard
  apply Set.notMem_empty z
  rw [← he]
  refine Set.mem_iInter₂.mpr fun i hi => ?_
  let k : s := ⟨i,hi⟩
  refine convexHull_min ?_ (hc i hi) (hz (x k))
  rintro y ⟨⟨j,rfl⟩,hne⟩
  exact hother j i hi fun heq => hne (Set.mem_singleton_iff.mpr
    (congrArg x (Subtype.ext heq.symm : j = k)))

/-- Induction on the number of indices, as in the hint on page 140.
Indices distinguish repeated members of the family. -/
theorem subfamily (s : Finset ι) (hsize : d + 1 ≤ s.card)
    (hc : ∀ i ∈ s, Convex ℝ (C i)) (he : (⋂ i ∈ s, C i) = ∅) :
    ∃ t ⊆ s, t.card = d + 1 ∧ (⋂ i ∈ t, C i) = ∅ := by
  classical
  generalize hk : s.card = k at hsize
  induction k, hsize using Nat.le_induction generalizing s with
  | base => exact ⟨s,Finset.Subset.refl s,hk,he⟩
  | succ k hle ih =>
    obtain ⟨i,hi,hdel⟩ := erase_one C s (by omega) hc he
    obtain ⟨t,ht,hcard,hnull⟩ := ih (s.erase i)
      (fun j hj => hc j (Finset.mem_of_mem_erase hj)) hdel
      (by rw [Finset.card_erase_of_mem hi,hk]; omega)
    exact ⟨t,ht.trans (Finset.erase_subset _ _),hcard,hnull⟩

/-- Exercise 3.31 / Theorem 3.44, with exactly d+1 indices. -/
theorem helly {h : ℕ} (F : Fin h → Set (Fin d → ℝ)) (hsize : d + 1 ≤ h)
    (hc : ∀ i, Convex ℝ (F i)) (he : (⋂ i, F i) = ∅) :
    ∃ t : Finset (Fin h), t.card = d + 1 ∧ (⋂ i ∈ t, F i) = ∅ := by
  obtain ⟨t,_,ht,hm⟩ := subfamily F Finset.univ (by simpa using hsize)
    (fun i _ => hc i) (by simpa using he)
  exact ⟨t,ht,hm⟩

end Exercise331
