/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PlaneLine

/-! A successful coordinate equation suffices to solve the planar instance.
No line or restriction oracle is provided to the algorithm. -/
namespace EllipsoidCut.Grid.Eliminate
open EncodingSize FixedQuery Opaque
open scoped Matrix

def planar (a : Parameters) (K e L : ℕ) (p : Plan 2) (c : Vec 2) :
    Option (Axis.Result 2) × ℕ :=
  let z := select (n:=1) a L p
  match z.1 with
  | none => (none,z.2+1)
  | some h =>
    let y := onLine K e L (source p) h c
    (some y.1,z.2+1+y.2)

theorem family_planar {ι : Type*} {len : ι → ℕ} {P : ι → Set (V 2)}
    (h : IsWellDescribedFamily len (fun _ => 2) P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ a : Parameters, ∃ K e : ℕ, ∃ σ : Polynomial ℕ, ∀ i, Bornology.IsBounded (P i) →
      ∀ c : Vec 2,
      let z := planar a K e (len i) (p i).program c
      z.2 ≤ σ.eval (len i+rationalVector c) ∧
      match (select (n:=1) a (len i) (p i).program).1 with
      | none => z.1 = none
      | some g => g.Valid (P i) ∧ ∃ y, z.1 = some y ∧ Axis.Correct (P i) c y := by
  obtain ⟨a,u,hu⟩ := select_uniform (dim:=fun _ => 1) h p π speed
  let J := {z : ι × Chart 1 // Bornology.IsBounded (P z.1) ∧
    (select (n:=1) a (len z.1) (p z.1).program).1 = some z.2}
  let L := fun j : J => len j.val.1
  let T := fun j : J => P j.val.1
  let g := fun j : J => j.val.2
  obtain ⟨b,hb⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily L (fun _ => 2) T :=
    (isWellDescribedFamily_iff _ _ _).mpr ⟨b,fun j => hb j.val.1⟩
  have good (j : J) := hu j.val.1 Nat.zero_lt_one j.property.1
  have valid (j : J) := (good j).2 (g j) j.property.2
  have hs : Rate L (fun j => size (g j)) := ⟨u,fun j => (valid j).2.trans (good j).1⟩
  obtain ⟨K,e,v,hv⟩ := line_uniform hj g hs (fun j => (valid j).1)
    (fun j => source (p j.val.1).program) (fun j q => ((p j.val.1).execution q).1) π
    (fun j => speed j.val.1)
  refine ⟨a,K,e,u+1+v,fun i hd c => ?_⟩
  have hq := (hu i Nat.zero_lt_one hd).1.trans (poly_mono u
    (Nat.le_add_right _ (rationalVector c)))
  simp only [planar,Polynomial.eval_add,Polynomial.eval_one]
  cases eq : (select (n:=1) a (len i) (p i).program).1 with
  | none => exact ⟨(Nat.add_le_add_right hq _).trans (Nat.le_add_right _ _),rfl⟩
  | some s =>
    let j : J := ⟨(i,s),hd,eq⟩
    obtain ⟨he,ht⟩ := hv j hd c
    exact ⟨Nat.add_le_add (Nat.add_le_add_right hq _) ht,(valid j).1,_,rfl,he⟩

end EllipsoidCut.Grid.Eliminate
