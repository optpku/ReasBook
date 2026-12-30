/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveGate

/-! A single family indexed by the instance, objective and threshold.
In particular the feasibility parameters are fixed before bisection. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

structure Task (dim : ι → ℕ) where
  i : ι
  c : Vec (dim i)
  t : ℚ

def Task.length (j : Task dim) (len : ι → ℕ) := len j.i+rationalVector j.c+rational j.t

lemma described (h : IsWellDescribedFamily len dim P) :
    IsWellDescribedFamily (fun j : Task dim => j.length len) (fun j => dim j.i)
      (fun j => above (P j.i) j.c j.t) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨a+Polynomial.X,fun j => ?_⟩
  obtain ⟨d,m,A,b,e,hw,hb⟩ := ha j.i
  have hl : len j.i ≤ j.length len := by unfold Task.length; omega
  have he := poly_mono a hl
  rw [e,Polynomial.eval_add,Polynomial.eval_X]
  refine ⟨d.trans hl,m+1,_,_,description A b j.c j.t,?_,?_⟩
  · intro i k
    cases i using Fin.cases with
    | zero =>
      change rational ((-j.c) k) ≤ _
      rw [Pi.neg_apply,Cell.neg_size]
      exact (coord_bits _ _).trans (by unfold Task.length; omega)
    | succ i =>
      change rational (A i k) ≤ _
      exact ((hw i k).trans he).trans (Nat.le_add_right _ _)
  · intro i
    cases i using Fin.cases with
    | zero =>
      change rational (-j.t) ≤ _
      rw [Cell.neg_size]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
    | succ i => exact ((hb i).trans he).trans (Nat.le_add_right _ _)

lemma restricted_rate (p : ∀ i, Source (dim i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ (j : Task dim) q, ((restrict (p j.i) j.c j.t).ask q).2 ≤
      σ.eval (j.length len+rationalVector q) := by
  let I := Σ j : Task dim, Vec (dim j.i)
  let L := fun z : I => z.1.length len+rationalVector z.2
  have c : Rate L (fun z => rationalVector z.1.c) := Rate.small fun z => by
    unfold L Task.length; omega
  have t : Rate L (fun z => rational z.1.t) := Rate.small fun z => by
    unfold L Task.length; omega
  have q : Rate L (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have u : Rate L L := Rate.small fun _ => le_rfl
  have a := Rate.const L 1
  have b := Rate.const L 2
  have g := Rate.const L 3
  have w := (q.add c).add t
  have r := ((w.bits.add (w.add ((b.mul w).add g)).bits).add a).add (a.add w)
  obtain ⟨σ,hσ⟩ := (((c.add t).add (r.add a)).add g).add (u.eval π)
  refine ⟨σ,fun j x => (restrict_cost _ _ _ _).trans ((Nat.add_le_add_left
    ((speed j.i x).trans (poly_mono π ?_)) _).trans (hσ ⟨j,x⟩))⟩
  dsimp only [L,Task.length]
  omega

abbrev Test (n : ℕ) := ℚ → ShapePanel.Answer n × ℕ

def threshold (r : Parameters) (L : ℕ) (p : Source n) (c : Vec n) : Test n :=
  fun t => ShapePanel.decideSet r (L+rationalVector c+rational t) (restrict p c t)

theorem thresholds (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, Bornology.IsBounded (P i) → ∀ c t,
      let z := threshold r (len i) (p i) c t
      ShapePanel.Decides (above (P i) c t) z.1 ∧ (∀ x, z.1 = .yes x → rationalVector x ≤ z.2) ∧
      z.2 ≤ σ.eval (len i+rationalVector c+rational t) := by
  obtain ⟨u,hu⟩ := restricted_rate p π speed
  obtain ⟨r,σ,hσ⟩ := ShapePanel.uniform (described h) (fun j => restrict (p j.i) j.c j.t)
    (fun j => restrict_ok _ (ok j.i) _ _) u hu
  refine ⟨r,σ,fun i hb c t => ?_⟩
  obtain ⟨ho,hc⟩ := hσ ⟨i,c,t⟩ (hb.subset (fun _ hx => hx.1))
  exact ⟨ho,fun _ e => ShapePanel.paid _ _ _ e,hc⟩

end EllipsoidCut.Grid.Objective
