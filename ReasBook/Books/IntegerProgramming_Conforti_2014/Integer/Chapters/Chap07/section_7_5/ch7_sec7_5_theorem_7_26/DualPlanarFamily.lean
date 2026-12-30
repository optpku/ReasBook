/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualPlane

/-! Plane theorem with no promise about dimension of the affine hull,
emptiness, boundedness, pointedness, or the choice among valid answers. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Support
open scoped Matrix
variable {ι : Type*} {len : ι → ℕ} {P : ι → Set (V 2)}

def solvePlane (k e K d L : ℕ) (p : Solver 2) (q : Vec 2) : Action 2 × ℕ :=
  let z := p.ask 0
  let w := 22+(z.2+z.1.size)
  if z.1.isEmpty then (.cut 0 (-1),w)
  else
    let a := planar k e K d L p q
    (a.1,w+a.2)

theorem family_plane (h : IsWellDescribedFamily len (fun _ => 2) P)
    (p : ι → Solver 2) (ok : ∀ i q, Valid (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ k e K d : ℕ, ∃ σ : Polynomial ℕ, ∀ i q,
      Separates (P i) q (solvePlane k e K d (len i) (p i) q).1 ∧
      (solvePlane k e K d (len i) (p i) q).2 ≤ σ.eval (len i+rationalVector q) := by
  let J := {i : ι // (P i).Nonempty}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun _ => 2)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨k,e,K,d,u,hu⟩ := planar_nonempty hj (fun j => j.property) (fun j => p j.val)
    (fun j => ok j.val) π (fun j => speed j.val)
  let X := (Polynomial.X : Polynomial ℕ)
  refine ⟨k,e,K,d,22+π.comp (X+Polynomial.C (rationalVector (0:Vec 2)))+u,fun i q => ?_⟩
  have hv := (speed i 0).trans (poly_mono π
    (Nat.add_le_add_right (Nat.le_add_right _ (rationalVector q)) _))
  simp only [Solver.cost] at hv
  simp only [solvePlane,Support.empty_iff _ (ok i),X,Polynomial.eval_add,Polynomial.eval_comp,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_ofNat]
  split
  · rename_i he
    exact ⟨by simp [Separates,he,realVec,dotProduct],(Nat.add_le_add_left hv 22).trans
      (Nat.le_add_right _ _)⟩
  · rename_i he
    obtain ⟨ho,hc⟩ := hu ⟨i,Set.nonempty_iff_ne_empty.mpr he⟩ q
    exact ⟨ho,Nat.add_le_add (Nat.add_le_add_left hv 22) hc⟩

theorem tree_plane (h : IsWellDescribedFamily len (fun _ => 2) P)
    (p : ι → Tree 2) (ok : ∀ i q, Valid (P i) q ((p i).eval q))
    (π : Polynomial ℕ) (speed : ∀ i q, (p i).solver.cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ k e K d : ℕ, ∃ σ : Polynomial ℕ, ∀ i q,
      Separates (P i) q (solvePlane k e K d (len i) (p i).solver q).1 ∧
      (solvePlane k e K d (len i) (p i).solver q).2 ≤ σ.eval (len i+rationalVector q) :=
  family_plane h (fun i => (p i).solver)
    (fun i q => by change Valid (P i) q ((p i).run q).1; rw [Tree.correct]; exact ok i q) π speed

end EllipsoidCut.Grid.DualLevel
