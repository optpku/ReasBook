/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_30.Domains

namespace Crucipixel.Page95
open Search

def cross : List (List Word) → List Picture
  | [] => [[]]
  | l :: t => l.flatMap fun w => (cross t).map (w :: ·)

lemma cross_mem {ι : Type} (v : ι → Word) (d : ι → List Word)
    (h : ∀ i, v i ∈ d i) (l : List ι) : l.map v ∈ cross (l.map d) := by
  induction l with
  | nil => simp [cross]
  | cons i l ih =>
    exact List.mem_flatMap.mpr ⟨_,h i,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

def candidates := cross ((List.finRange 10).map r3)

theorem included {x} (h : solution R C x) : read x ∈ candidates := by
  have hx := necessary h
  change List.ofFn (fun i => List.ofFn (fun j => x (i,j))) ∈ _
  rw [List.ofFn_eq_map]
  exact cross_mem _ _ hx _

/-- Only column tests remain necessary. The original validity test
separately checks the four survivors in both directions. -/
def pass (a : Picture) : Bool :=
  (List.finRange 10).all fun j => line (fun i => load 10 10 a (i,j)) == C j

theorem passes {x} (h : solution R C x) : pass (read x) = true := by
  unfold pass
  rw [load_read]
  exact List.all_eq_true.mpr fun j _ => beq_iff_eq.mpr (h.2.2 j)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem census : candidates.length = 144 ∧ candidates.filter pass = pictures := by
  decide +kernel

theorem exactly {x : Square} : solution R C x ↔ read x ∈ pictures := by
  constructor
  · intro h
    rw [← census.2]
    exact List.mem_filter.mpr ⟨included h,passes h⟩
  · intro h
    simpa only [load_read] using (witness h).2

theorem model_iff {x : Square} : model R C x ↔ read x ∈ pictures :=
  (exercise_2_30 R C x).trans exactly

theorem all_grids {x : Square} : x ∈ grids ↔ solution R C x := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (witness ha).2
  · intro hx
    exact List.mem_map.mpr ⟨_,exactly.mp hx,load_read x⟩

theorem four : grids.Nodup ∧ grids.length = 4 ∧ ∀ x, model R C x ↔ x ∈ grids := by
  have e : grids.map read = pictures := by
    rw [grids,List.map_map]
    exact List.map_congr_left (l := pictures) (f := read ∘ load 10 10) (g := id)
      (fun a ha => (witness ha).1) |>.trans (List.map_id _)
  exact ⟨List.Nodup.of_map read (e.symm ▸ listed.2),
    by rw [grids,List.length_map,listed.1],
    fun x => (exercise_2_30 ..).trans all_grids.symm⟩

theorem cardinal : {x : Square | solution R C x}.ncard = 4 := by
  classical
  have e : {x : Square | solution R C x} = (grids.toFinset : Set Square) := by
    ext x
    rw [Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset,all_grids]
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup four.1,four.2.1]

theorem black_count {x} (h : solution R C x) : count x = 52 := by
  have e := (totals ((exercise_2_30 ..).mpr h)).1
  rw [← e]
  exact (mass_eq rowHints).symm.trans (by decide +kernel : mass rowHints = 52)

def fifth := solveWith R C (fun x => !(pictures.contains (read x)))

lemma none_left {m n : ℕ} (r : Fin m → List ℕ) (c : Fin n → List ℕ)
    (ps : List Picture) (full : ∀ x, model r c x → read x ∈ ps) :
    solveWith r c (fun x => !(ps.contains (read x))) = none := by
  have h := solveWith_correct r c (fun x => !(ps.contains (read x)))
  cases e : solveWith r c (fun x => !(ps.contains (read x))) with
  | none => rfl
  | some x =>
    rw [e,Correct] at h
    have yes := full x h.1
    have no := h.2
    simp [yes] at no

theorem no_fifth : fifth = none :=
  none_left R C pictures (fun _ h => model_iff.mp h)

end Crucipixel.Page95
