/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.FreeSeparation

/-! Arbitrary callbacks on polyhedra whose recession cone is a line,
in every ambient dimension at least two. All chart selection data come
from the single coordinate scan performed by solve. -/
namespace EllipsoidCut.Grid.FreeAxis
open EncodingSize FixedQuery Homogeneous Support Eliminate
open scoped Matrix
variable {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

theorem uniform (h : IsWellDescribedFamily len dim P) (hne : ∀ i, (P i).Nonempty)
    (hl : ∀ i, LineCone (P i)) (p : ∀ i, Solver (dim i))
    (ok : ∀ i q, Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 1 < dim i → ∀ q : Vec (dim i),
      Separates (P i) q (solve r (len i) (p i) q).1 ∧
      (solve r (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hd (i) := (hw i).1
  obtain ⟨u,hu⟩ := scan_uniform hd p π speed
  choose a ha using fun i => found (hne i) (hl i) (p i) (ok i)
  have hs : Rate (fun i => len i+1) (fun i => size (chart (a i))) := by
    refine ⟨u,fun i => ?_⟩
    exact ((hu i).2 _ (ha i).1).trans ((hu i).1.trans (poly_mono u (Nat.le_succ _)))
  have hv (i) := valid (hne i) (hl i) (ha i).2
  have ht := polar_description h hne
  obtain ⟨b,hb⟩ := callback_rate hd p π speed
  obtain ⟨r,v,hr⟩ := step_uniform ht (fun i => chart (a i)) hs hv
    (fun i => boxed (p i)) (fun i => callback_ok _ (ok i)) b hb
  have hy := Truncate.region_family (Opaque.cone_family h hne)
    (Rate.const (fun i => len i+1) 0)
  obtain ⟨_,hg⟩ := family_generators hy
  let J := Σ i, Vec (dim i)
  obtain ⟨σ,hσ⟩ := cost_rate (Q:=fun z : J => rationalVector z.2) (dim:=fun z => dim z.1)
    (len:=fun z => len z.1) (fun z => hd z.1) u v
  refine ⟨r,σ,fun i hn q => ?_⟩
  obtain ⟨_,m,A,d,e,_⟩ := hw i
  obtain ⟨k,y,eq,_⟩ := hg i (Truncate.bounded _ _)
  have hi := interior_reduced e (hne i) (hl i) eq (ha i).2
  obtain ⟨hc,hf⟩ := hr i hn (Homogeneous.bounded _) (lift q)
  obtain ⟨ho,hc'⟩ := solve_ok e r (len i) (p i) q (a i) u v (ha i).1 (hu i).1 ⟨hc,hf hi⟩
  exact ⟨ho,hc'.trans (hσ ⟨i,q⟩)⟩

theorem family_line (h : IsWellDescribedFamily len dim P) (p : ∀ i, Solver (dim i))
    (ok : ∀ i q, Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 1 < dim i → (P i).Nonempty →
      LineCone (P i) → ∀ q : Vec (dim i),
      Separates (P i) q (solve r (len i) (p i) q).1 ∧
      (solve r (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  let J := {i : ι // (P i).Nonempty ∧ LineCone (P i)}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨r,v,hv⟩ := uniform hj (fun j => j.property.1) (fun j => j.property.2)
    (fun j => p j.val) (fun j => ok j.val) π (fun j => speed j.val)
  exact ⟨r,v,fun i hd he hl => hv ⟨i,he,hl⟩ hd⟩

theorem tree_line (h : IsWellDescribedFamily len dim P) (p : ∀ i, Tree (dim i))
    (ok : ∀ i q, Valid (P i) q ((p i).eval q))
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).solver.cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 1 < dim i → (P i).Nonempty →
      LineCone (P i) → ∀ q : Vec (dim i),
      Separates (P i) q (solve r (len i) (p i).solver q).1 ∧
      (solve r (len i) (p i).solver q).2 ≤ σ.eval (len i+rationalVector q) :=
  family_line h (fun i => (p i).solver)
    (fun i q => by change Valid (P i) q ((p i).run q).1; rw [Tree.correct]; exact ok i q) π speed

end EllipsoidCut.Grid.FreeAxis
