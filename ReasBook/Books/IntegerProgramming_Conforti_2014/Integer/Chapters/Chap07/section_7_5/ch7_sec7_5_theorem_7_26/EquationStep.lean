/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.EquationFamily

/-! One complete dimension drop on a successful automatic equation test.
The cost bound applies also when further dimension drops are needed.
No output of this step is interpreted as an infeasibility certificate. -/
namespace EllipsoidCut.Grid.Eliminate
open EncodingSize FixedQuery Opaque
open scoped Matrix
variable {n m : ℕ}

lemma raw_cost (r : Parameters) (L : ℕ) (p : Source (n+1)) (h : Chart n) (c : Vec (n+1))
    (σ : Polynomial ℕ)
    (ha : let g := (objective h c).1.1
          (Callback.convertPlan r L (compile h p).code g).2 ≤ σ.eval (L+rationalVector g)) :
    (run r L p h c).2 ≤ totalCost σ L n (size h) (rationalVector c) := by
  have hu := row_le h (g:=c) (b:=0) (Nat.add_le_add_left (show rational 0 ≤ 2 by decide)
    (rationalVector c))
  have hg := (Nat.le_add_right _ _).trans ((written h c 0).trans hu)
  have hw := ha.trans (poly_mono σ (Nat.add_le_add_left hg _))
  simp only [run,totalCost]
  split <;> rename_i he
  · exact (Nat.add_le_add_right (Nat.add_le_add hu hw) _).trans (Nat.le_add_right _ _)
  · have hx := (Nat.le_add_right _ _).trans ((Callback.conversion_size he).trans hw)
    have ht := (restore_le h c _).trans (back_mono _ _ _ hx)
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hu hw) _) ht

theorem step_uniform {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i+1))}
    (h : IsWellDescribedFamily len (fun i => dim i+1) P) (s : ∀ i, Chart (dim i))
    (hs : Rate len (fun i => size (s i))) (hv : ∀ i, (s i).Valid (P i))
    (p : ∀ i, Source (dim i+1)) (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 1 < dim i → Bornology.IsBounded (P i) →
      ∀ c : Vec (dim i+1),
      let z := run r (len i) (p i) (s i) c
      z.2 ≤ σ.eval (len i+rationalVector c) ∧
      ((interior (reduced (s i) (P i))).Nonempty → ∃ y, z.1 = some y ∧ Axis.Correct (P i) c y) := by
  have ht := reduced_family h s hs
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff _ _ _).mp ht
  have hd (i) := (hw i).1
  let f := fun i => (compile (s i) (p i)).code
  obtain ⟨u,hu⟩ := compiled_rate hd s hs p π speed
  obtain ⟨r,a,ha⟩ := Callback.coded_optimization ht f (fun i => compile_ok _ _ (ok i)) u hu
  obtain ⟨v,hv'⟩ := full_polynomial (ι:=Σ i, Vec (dim i)) r u (dim:=fun z => dim z.1)
    (len:=fun z => len z.1) (bits:=fun z => rationalVector z.2) (fun z => hd z.1)
  let I := Σ i, Vec (dim i+1)
  have hS : Rate (fun z : I => len z.1) (fun z => size (s z.1)) := by
    obtain ⟨g,hg⟩ := hs
    exact ⟨g,fun z => hg z.1⟩
  obtain ⟨σ,hσ⟩ := total_rate (C:=fun z : I => rationalVector z.2) (fun z => hd z.1) hS v
  refine ⟨r,σ,fun i hn hb c => ⟨?_,fun hi => ?_⟩⟩
  · let g := (objective (s i) c).1.1
    have hg := (raw hn r (len i) (f i) u (hu i) g).1.trans (hv' ⟨i,g⟩)
    exact (raw_cost r _ _ _ _ v hg).trans (hσ ⟨i,c⟩)
  · exact (run_spec r _ _ _ _ (hv i) a (ha i hn (reduced_bounded _ hb) hi _)).1

def automatic (a r : Parameters) (L : ℕ) (p : Plan (n+1)) (c : Vec (n+1)) :
    Option (Axis.Result (n+1)) × ℕ :=
  let z := select a L p
  match z.1 with
  | none => (none,z.2+1)
  | some h =>
    let y := run r L (source p) h c
    (y.1,z.2+1+y.2)

theorem family_step {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i+1))}
    (h : IsWellDescribedFamily len (fun i => dim i+1) P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ a r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 1 < dim i → Bornology.IsBounded (P i) →
      ∀ c : Vec (dim i+1),
      let z := automatic a r (len i) (p i).program c
      z.2 ≤ σ.eval (len i+rationalVector c) ∧
      match (select a (len i) (p i).program).1 with
      | none => z.1 = none
      | some g => g.Valid (P i) ∧ ((interior (reduced g (P i))).Nonempty →
          ∃ y, z.1 = some y ∧ Axis.Correct (P i) c y) := by
  obtain ⟨a,u,hu⟩ := select_uniform h p π speed
  let J := {z : Σ i, Chart (dim i) // 1 < dim z.1 ∧ Bornology.IsBounded (P z.1) ∧
    (select a (len z.1) (p z.1).program).1 = some z.2}
  let L := fun j : J => len j.val.1
  let D := fun j : J => dim j.val.1
  let T := fun j : J => P j.val.1
  let g := fun j : J => j.val.2
  obtain ⟨b,hb⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily L (fun j => D j+1) T :=
    (isWellDescribedFamily_iff _ _ _).mpr ⟨b,fun j => hb j.val.1⟩
  have good (j : J) := hu j.val.1 (Nat.zero_lt_of_lt j.property.1) j.property.2.1
  have valid (j : J) := (good j).2 (g j) j.property.2.2
  have hs : Rate L (fun j => size (g j)) := ⟨u,fun j => (valid j).2.trans (good j).1⟩
  obtain ⟨r,v,hv⟩ := step_uniform hj g hs (fun j => (valid j).1)
    (fun j => source (p j.val.1).program) (fun j q => ((p j.val.1).execution q).1) π
    (fun j => speed j.val.1)
  refine ⟨a,r,u+1+v,fun i hn hd c => ?_⟩
  have hq := (hu i (Nat.zero_lt_of_lt hn) hd).1.trans (poly_mono u
    (Nat.le_add_right _ (rationalVector c)))
  simp only [automatic,Polynomial.eval_add,Polynomial.eval_one]
  cases e : (select a (len i) (p i).program).1 with
  | none => exact ⟨(Nat.add_le_add_right hq _).trans (Nat.le_add_right _ _),rfl⟩
  | some s =>
    let j : J := ⟨⟨i,s⟩,hn,hd,e⟩
    obtain ⟨ht,he⟩ := hv j hn hd c
    exact ⟨Nat.add_le_add (Nat.add_le_add_right hq _) ht,(valid j).1,he⟩

end EllipsoidCut.Grid.Eliminate
