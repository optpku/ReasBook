/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Weights
import Mathlib.Data.List.Nodup

/-! The maximum adjacency ordering lemma for the Stoer–Wagner algorithm. -/
namespace Subtour723
open EncodingSize
variable {n m : ℕ} {E : Edges n m} {x : Fin m → ℚ}

/-- For each unselected label opposite the last selected label, its
same-side weight into the prefix is covered by cut edges inside the prefix. -/
def Inv (E : Edges n m) (x : Fin m → ℚ) (s : Fin n) (R : List (Fin n)) : Prop :=
  ∀ c : Side n, ∀ u ∈ R, c u ≠ c s →
    weight x (same E R c u) ≤ weight x (past E R c)

lemma start {s : Fin n} {R : List (Fin n)} (hx : ∀ i, 0 ≤ x i)
    (hE : ∀ i, (E i).1 ∈ s::R ∧ (E i).2 ∈ s::R) : Inv E x s R := by
  intro c u hu h
  apply mono_weight hx
  intro i
  have he := hE i
  simp [same,score,touch,past,cut,List.mem_cons] at he ⊢
  grind

/-- When the chosen label switches sides, the new crossing edges pay for
the rest of its score. -/
lemma switch {R T : List (Fin n)} {s v : Fin n}
    (hx : ∀ i, 0 ≤ x i) (inv : Inv E x s R)
    (hv : v ∈ R) (ht : ∀ z, z ∈ T ↔ z ∈ R ∧ z ≠ v)
    (c : Side n) (h : c v ≠ c s) :
    weight x (score E R v) ≤ weight x (past E T c) := by
  let b : Mask m := fun i => score E R v i && cut E c i
  apply le_trans (b := weight x (same E R c v) + weight x b)
  · apply split_weight hx
    intro i hi
    simp [b,same,hi]
  apply le_trans (add_le_add_left (inv c v hv h) _)
  apply add_weight hx
  · intro i
    simp [b,past,score,touch,cut,ht]
    grind
  · intro i
    simp [b,past,score,touch,cut]
    grind

lemma preserve {R T : List (Fin n)} {s v : Fin n}
    (hx : ∀ i, 0 ≤ x i) (inv : Inv E x s R)
    (hv : v ∈ R) (ht : ∀ z, z ∈ T ↔ z ∈ R ∧ z ≠ v)
    (hmax : ∀ u ∈ R, weight x (score E R u) ≤ weight x (score E R v)) :
    Inv E x v T := by
  intro c u hu h
  have hut := (ht u).mp hu
  by_cases hvs : c v = c s
  · apply le_trans (b := weight x (same E R c u))
    · apply mono_weight hx
      intro i
      simp [same,score,touch,cut,ht]
      grind
    apply le_trans (inv c u hut.1 (by grind))
    apply mono_weight hx
    intro i
    simp [past,ht]
    grind
  · apply le_trans _ (switch hx inv hv ht c hvs)
    apply le_trans _ (hmax u hut.1)
    apply mono_weight hx
    intro i
    simp [same,score,touch,cut,ht]
    grind

lemma last_pair {s t : Fin n} (hx : ∀ i, 0 ≤ x i) (inv : Inv E x s [t])
    (c : Side n) (h : c t ≠ c s) :
    weight x (cut E (single t)) ≤ weight x (cut E c) := by
  have he := switch (T:=[]) hx inv (v:=t) (by simp) (by simp) c h
  apply le_trans _ (he.trans (mono_weight hx (by simp [past])))
  apply mono_weight hx
  intro i
  simp [cut,single,score,touch]
  grind

end Subtour723
