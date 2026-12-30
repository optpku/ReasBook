/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.FixedSearch

/-! Use the certified radius on the first LP. The second phase uses
a bound on the original entries in the homogeneous separator and the
actual anchor obtained in the first phase. -/
namespace LPCalls.Dense.Fixed
open EncodingSize EllipsoidCut EllipsoidCut.Grid FixedQuery
open EllipsoidCut.Grid.Objective EllipsoidCut.Grid.Opaque EllipsoidCut.Grid.Eliminate

def box (i : Data) := Truncate.region (constraints i) (primal.scale (width i))

lemma box_small (i : Data) : Small (box i) (width i) :=
  ⟨i.2.m,i.2.A,i.2.b,primal.scale (width i),rfl,le_rfl,
    (Explicit722.Constants.major_sq (width i)).le⟩

lemma radius (i : Data) : Truncate.Sufficient (constraints i) (primal.scale (width i)) :=
  Explicit722.Constants.radius i.2.A i.2.b

theorem primal_ok : ∃ σ : Polynomial ℕ, ∀ i c,
    let z := first primal (width i) (scanner i) c
    Solved (box i) c z.1 ∧ z.2 ≤ σ.eval (width i+rationalVector c) := by
  have l : Rate width width := Rate.small fun _ => le_rfl
  obtain ⟨b,hb⟩ := wrap_rate (fun i => (box_small i).dim) (l.maj 0 2)
    (fun i => (scanner i).code) scanBound scan_cost
  obtain ⟨v,hv⟩ := optimize_box box_small (fun i => ShapePanel.clip (primal.scale (width i)) (scanner i))
    (fun i => wrap_ok _ _ (separates i)) b hb
  obtain ⟨σ,hσ⟩ := phase_rate (ι:=Σ i : Data, Vec i.1) (L:=fun z => width z.1)
    (C:=fun z => rationalVector z.2) primal v 0
  exact ⟨σ,fun i c => ⟨(hv i c).1,(Nat.add_le_add_left (hv i c).2 _).trans (hσ ⟨i,c⟩)⟩⟩

abbrev Hit := Reached width Sigma.fst scanner primal
def costInput (j : Hit) := width j.i + rationalVector j.c
def clippedCone (j : Hit) := Truncate.region (Truncate.directions (constraints j.i)) 0

lemma anchor (j : Hit) : realVec j.x ∈ constraints j.i := by
  obtain ⟨_,h⟩ := primal_ok
  have hv := (h j.i j.c).1
  rw [j.hit] at hv
  exact hv.1.1.1

lemma anchor_size : Rate costInput (fun j => rationalVector j.x) := by
  obtain ⟨σ,h⟩ := primal_ok
  exact ⟨σ,fun j => (Nat.le_add_right ..).trans
    ((first_paid j.hit).trans (h j.i j.c).2)⟩

lemma reset_rhs (i : Data) : length i.2.A 0 ≤ length i.2.A i.2.b := by
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro k _
  change rational 0 ≤ rational (i.2.b k)
  have hd := Nat.size_pos.mpr (i.2.b k).den_pos
  rw [show rational 0 = 2 by decide,rational_eq]
  omega

lemma cone_small (j : Hit) : Small (clippedCone j) (costInput j+1) := by
  have h : (rational_matrix_polyhedron j.i.2.A j.i.2.b).Nonempty := ⟨_,anchor j⟩
  refine ⟨j.i.2.m,j.i.2.A,0,0,?_,?_,Nat.zero_le _⟩
  · exact congrArg (fun P => Truncate.region P 0) (Truncate.directions_eq h)
  · exact (Nat.add_le_add_left (reset_rhs j.i) _).trans
      ((Nat.le_add_right (width j.i) _).trans (Nat.le_succ _))

lemma entry_scale (j : Hit) : length j.i.2.A j.i.2.b ≤ recession.scale (costInput j) := by
  simp only [Phase.scale,recession,major,pow_one,zero_add,one_mul,costInput,width]
  omega

def lifted (j : Hit) :=
  liftSource (scanner j.i) (recession.scale (costInput j)) j.x

lemma lifted_ok (j : Hit) (q) : Separates (sectionP (constraints j.i)) q
    ((ShapePanel.clip 0 (lifted j)).ask q).1 := by
  obtain ⟨ha,hb,_⟩ := entries j.i.2.A j.i.2.b
  exact section_ok (fun r k => (ha r k).trans (entry_scale j))
    (fun r => (hb r).trans (entry_scale j)) (scanner j.i) (separates j.i) (anchor j) q

def slice (j : Hit) := atZero (scanner j.i) (recession.scale (costInput j)) j.x

lemma slice_ok (j : Hit) (q) : Separates (clippedCone j) q ((slice j).ask q).1 := by
  rw [clippedCone,← zero_region]
  exact compile_ok _ _ (lifted_ok j) q

lemma slice_rate : ∃ σ : Polynomial ℕ, ∀ j q,
    ((slice j).ask q).2 ≤ σ.eval (costInput j+1+rationalVector q) := by
  let L := fun j : Hit => costInput j + 1
  have hd (j : Hit) : j.i.1 ≤ costInput j := (box_small j.i).dim.trans (Nat.le_add_right ..)
  have hl : Rate costInput costInput := Rate.small fun _ => le_rfl
  obtain ⟨ρ,hρ⟩ := lift_rate hd (hl.maj 0 1) (fun j => scanner j.i) scanBound
    (fun j q => (scan_cost j.i q).trans (poly_mono _ (Nat.add_le_add_right
      (Nat.le_add_right ..) _))) (fun j => j.x) anchor_size
  obtain ⟨u,hu⟩ := wrap_rate (fun j => Nat.succ_le_succ (hd j)) (Rate.const L 0)
    (fun j => (lifted j).code) ρ hρ
  have hd' (j : Hit) : j.i.1 ≤ L j := (cone_small j).dim
  have hw := DualLevel.pin_rate (Rate.small hd') (Rate.const L 0) (fun _ => .zero)
  exact compiled_rate hd' (fun j => DualLevel.pin j.i.1 0 .zero) hw
    (fun j => ShapePanel.clip 0 (lifted j)) u hu

theorem recession_ok : ∃ σ : Polynomial ℕ, ∀ j : Hit, ∀ c,
    let z := second recession (costInput j) (scanner j.i) j.x c
    (∃ d w, z.1 = some (d,w) ∧ Axis.Correct (clippedCone j) c (.finite d w)) ∧
    z.2 ≤ σ.eval (costInput j+rationalVector c) := by
  obtain ⟨u,hu⟩ := slice_rate
  obtain ⟨v,hv⟩ := optimize_box cone_small slice slice_ok u hu
  obtain ⟨σ,hσ⟩ := phase_rate (ι:=Σ j : Hit, Vec j.i.1) (L:=fun z => costInput z.1)
    (C:=fun z => rationalVector z.2) recession v 1
  refine ⟨σ,fun j c => ?_⟩
  obtain ⟨ho,hc⟩ := hv j c
  refine ⟨?_,(Nat.add_le_add_left hc _).trans (hσ ⟨j,c⟩)⟩
  change Solved _ _ (second recession (costInput j) (scanner j.i) j.x c).1 at ho
  cases he : (second recession (costInput j) (scanner j.i) j.x c).1 <;> rw [he] at ho
  case none => exact False.elim (Set.not_nonempty_iff_eq_empty.mpr ho (directions_nonempty _))
  case some y => exact ⟨y.1,y.2,rfl,ho⟩

end LPCalls.Dense.Fixed
