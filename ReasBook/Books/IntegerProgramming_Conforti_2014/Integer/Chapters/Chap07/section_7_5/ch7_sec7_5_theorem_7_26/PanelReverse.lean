/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelTruncate

/-! The three sections of the previous reduction now all close.
Positive ambient dimension, no restriction on the recession cone. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Support
open DualLevel (Request)
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i+1))}

def sections (r : Parameters) (k e K d L : ℕ) (p : Solver (n+1)) (q : Vec (n+1)) :=
  let D := DualLevel.exponent k e n L (rationalVector q)
  let z := DualLevel.search k e L q fun s =>
    asTrial (unboundedSet r K d (L+rationalVector q+1) (DualLevel.oracle q D s p))
  (z.1.getD .inside,z.2+1)

theorem nonempty_reverse (h : IsWellDescribedFamily len (fun i => dim i+1) P)
    (hne : ∀ i, (P i).Nonempty) (p : ∀ i, Solver (dim i+1))
    (ok : ∀ i q, Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ k e K d : ℕ, ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i q,
      Separates (P i) q (sections r k e K d (len i) (p i) q).1 ∧
      (sections r k e K d (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨k,e,b,hs,ht,hp⟩ := DualLevel.requests h hne p ok π speed
  let F := fun j : Request dim => j.program len k e p
  obtain ⟨K,d,r,u,hu⟩ := all_sets ht F (fun j q => (hp j q).1) b (fun j q => (hp j q).2)
  let t := fun j : Request dim => asTrial (unboundedSet r K d (j.base len+1) (F j))
  have spec (j : Request dim) := asTrial_ok (hu j)
  obtain ⟨v,hv⟩ := DualLevel.combined (c:=0) (len:=len) (P:=P) (k:=k) (e:=e)
    (fun i => (hw i).1) hs t (u+2)
    (fun j => ⟨(spec j).1,(spec j).2.1,by
      rw [Polynomial.eval_add,Polynomial.eval_ofNat]
      exact (spec j).2.2.1⟩)
  refine ⟨k,e,K,d,r,v+1,fun i q => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hv i q
  have hh := DualLevel.resolve ha (hb fun s => (spec ⟨i,q,s⟩).2.2.2)
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact ⟨hh,Nat.add_le_add_right hc 1⟩

def separate (r : Parameters) (k e K d L : ℕ) (p : Solver (n+1)) (q : Vec (n+1)) :
    Action (n+1) × ℕ :=
  let z := p.ask 0
  let w := 6*(n+1)+10+(z.2+z.1.size)
  if z.1.isEmpty then (.cut 0 (-1),w)
  else
    let a := sections r k e K d L p q
    (a.1,w+a.2)

theorem reverse (h : IsWellDescribedFamily len (fun i => dim i+1) P)
    (p : ∀ i, Solver (dim i+1)) (ok : ∀ i q, Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ k e K d : ℕ, ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i q,
      Separates (P i) q (separate r k e K d (len i) (p i) q).1 ∧
      (separate r k e K d (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  let J := {i : ι // (P i).Nonempty}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val+1)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨k,e,K,d,r,u,hu⟩ := nonempty_reverse hj (fun j => j.property) (fun j => p j.val)
    (fun j => ok j.val) π (fun j => speed j.val)
  let X := (Polynomial.X : Polynomial ℕ)
  refine ⟨k,e,K,d,r,6*X+10+π.comp (X+2*X)+u,fun i q => ?_⟩
  have hd := (ha i).1
  have hz : rationalVector (0:Vec (dim i+1)) ≤ 2*(dim i+1) := by
    rw [Nat.mul_comm]
    exact vec_le fun _ => by change rational 0 ≤ 2; decide
  have hv := (speed i 0).trans (poly_mono π (show len i+rationalVector (0:Vec (dim i+1)) ≤
    len i+rationalVector q+2*(len i+rationalVector q) by omega))
  simp only [Solver.cost] at hv
  simp only [separate,Support.empty_iff _ (ok i),X,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_ofNat]
  split
  · rename_i he
    exact ⟨by simp [Separates,he,realVec,dotProduct],by omega⟩
  · rename_i he
    obtain ⟨ho,hc⟩ := hu ⟨i,Set.nonempty_iff_ne_empty.mpr he⟩ q
    exact ⟨ho,Nat.add_le_add (by omega) hc⟩

theorem reverse_tree (h : IsWellDescribedFamily len (fun i => dim i+1) P)
    (p : ∀ i, Support.Tree (dim i+1)) (ok : ∀ i q, Valid (P i) q ((p i).eval q))
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).solver.cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ k e K d : ℕ, ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i q,
      Separates (P i) q (separate r k e K d (len i) (p i).solver q).1 ∧
      (separate r k e K d (len i) (p i).solver q).2 ≤ σ.eval (len i+rationalVector q) :=
  reverse h (fun i => (p i).solver)
    (fun i q => by change Valid (P i) q ((p i).run q).1; rw [Support.Tree.correct]; exact ok i q) π speed

end EllipsoidCut.Grid.ShapePanel
