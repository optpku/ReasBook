/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.RecessionProgram

/-! Uniform costs for the two bounded optimization calls. The reduction
needs no a priori information about boundedness of the feasible region
or of the objective. -/
namespace EllipsoidCut.Grid.Truncate
open EncodingSize FixedQuery Homogeneous
open scoped Matrix
variable {n m : ℕ}


theorem scanned {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hne : ∀ i, (P i).Nonempty)
    (p : ∀ i, Plan (dim i)) (hs : ∀ i, Slack.Scan (P i) (p i))
    (π : Polynomial ℕ) (speed : ∀ i x, ((p i).run x).2 ≤ π.eval (len i+rationalVector x)) :
    ∃ s : Settings, ∃ σ : Polynomial ℕ, ∀ i, 0 < dim i → ∀ c : Vec (dim i),
      Axis.Correct (P i) c (solve s (len i) (p i) c).1 ∧
      (solve s (len i) (p i) c).2 ≤ σ.eval (len i+rationalVector c) := by
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have dl (i) := (hd i).1
  obtain ⟨K,e,hr⟩ := family_radius h
  let H := fun i => major K e (len i)
  have hl : Rate len len := Rate.small fun _ => le_rfl
  have hh : Rate len H := hl.maj K e
  have ht := region_family h hh
  have h0 := Rate.const len 0
  have hu := region_family (cone_family h hne) h0
  have ne (i) := (hr i).nonempty (hne i)
  obtain ⟨ρ,hρ⟩ := Slack.small_query ht (fun _ => bounded _ _) ne p π speed
  unfold Slack.Scan at hs
  choose m A b eq hp using hs
  have w (i) : m i ≤ ρ.eval (len i) ∧
      (∀ j l, rational (A i j l) ≤ ρ.eval (len i)) ∧ (∀ j, rational (b i j) ≤ ρ.eval (len i)) := by
    obtain ⟨x,hx,hc⟩ := hρ i
    rw [hp i] at hc
    exact Slack.width _ _ (eq i ▸ hx.1) hc
  let f := fun i => clip (H i) (p i)
  let g := fun i => clip 0 (reset (p i)).1
  have sf (i) : Slack.Scan (region (P i) (H i)) (f i) := by
    simp only [f,hp,eq]
    exact ⟨_,_,_,region_eq _ _ _,clip_eq _ _ _⟩
  have sg (i) : Slack.Scan (region (directions (P i)) 0) (g i) := by
    have hne' : (rational_matrix_polyhedron (A i) (b i)).Nonempty := eq i ▸ hne i
    simp only [g,hp,eq,reset_eq,directions_eq hne']
    exact ⟨_,_,_,region_eq _ _ _,clip_eq _ _ _⟩
  obtain ⟨u,u'⟩ := test_rate dl hh (hl.eval ρ)
  obtain ⟨v,v'⟩ := test_rate dl h0 (hl.eval ρ)
  have uf (i) (q) : ((f i).run q).2 ≤ u.eval (len i+rationalVector q) := by
    simp only [f,hp]
    exact (test_le (w i).1 (w i).2.1
      (fun j => ((w i).2.2 j).trans (Nat.le_add_right _ 2)) _ _).trans (u' i q)
  have vg (i) (q) : ((g i).run q).2 ≤ v.eval (len i+rationalVector q) := by
    simp only [g,hp,reset_eq]
    exact (test_le (b:=0) (w i).1 (w i).2.1
      (fun _ => (show rational 0 ≤ 2 by decide).trans (Nat.le_add_left _ _)) _ _).trans (v' i q)
  obtain ⟨r,a,b',U,hU⟩ := Slack.scanned ht (fun _ => bounded _ _) ne f sf u uf
  obtain ⟨t,j,k,W,hW⟩ := Slack.scanned hu (fun _ => bounded _ _) (fun i => cone_nonempty (P i))
    g sg v vg
  let cfg : Settings := ⟨K,e,r,a,b',t,j,k⟩
  obtain ⟨σ,hσ⟩ := price_rate (ι:=Σ i, Vec (dim i)) (L:=fun z => len z.1)
    (d:=fun z => dim z.1) (C:=fun z => rationalVector z.2) (fun z => dl z.1) K e ρ U W
  refine ⟨cfg,σ,fun i hi c => ?_⟩
  have hz' : (reset (p i)).2 ≤ 2+ρ.eval (len i)*(3*(dim i*ρ.eval (len i)+ρ.eval (len i)+5)) := by
    rw [hp i]
    exact reset_le (w i).1 (w i).2.1 (w i).2.2
  obtain ⟨ok,hc⟩ := solve_spec cfg _ _ c (hr i) (hne i) hz' (hU i hi c) (hW i hi c)
  exact ⟨ok,hc.trans (hσ ⟨i,c⟩)⟩

theorem family_optimization {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i x, ((p i).program.run x).2 ≤ π.eval (len i+rationalVector x)) :
    ∃ s : Settings, ∃ σ : Polynomial ℕ, ∀ i, 0 < dim i → (P i).Nonempty →
      Slack.Scan (P i) (p i).program → ∀ c : Vec (dim i),
      Axis.Correct (P i) c (solve s (len i) (p i).program c).1 ∧
      (solve s (len i) (p i).program c).2 ≤ σ.eval (len i+rationalVector c) := by
  let J := {i : ι // (P i).Nonempty ∧ Slack.Scan (P i) (p i).program}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨s,σ,hσ⟩ := scanned hj (fun j => j.property.1) (fun j => (p j.val).program)
    (fun j => j.property.2) π (fun j => speed j.val)
  exact ⟨s,σ,fun i hi hn hs => hσ ⟨i,hn,hs⟩ hi⟩

end EllipsoidCut.Grid.Truncate
