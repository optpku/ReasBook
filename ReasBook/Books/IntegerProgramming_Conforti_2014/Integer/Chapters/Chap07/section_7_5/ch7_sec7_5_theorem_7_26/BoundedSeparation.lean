/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.HomogeneousCut

/-! A single reverse reduction covering every bounded polyhedron in
the family, without an affine-hull input, rank promise or nonemptiness test. -/
namespace EllipsoidCut.Grid.Homogeneous
open EncodingSize FixedQuery
open scoped Matrix
variable {n m : ℕ}

theorem bounded_separation {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hb : ∀ i, Bornology.IsBounded (P i))
    (s : ∀ i, LinearOptimizationSolver (P i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ p : Polynomial ℕ, ∀ i, 0 < dim i → ∀ q : Vec (dim i),
      Separates (P i) q (separate r (len i) (s i).program q).1 ∧
      (separate r (len i) (s i).program q).2 ≤ p.eval (len i+rationalVector q) := by
  obtain ⟨hd,hi⟩ := polar_family h hb
  obtain ⟨_,hw⟩ := (isWellDescribedFamily_iff len dim P).mp h
  have compact (i) : IsCompact (P i) := by
    obtain ⟨_,m,A,b,e,_⟩ := hw i
    rw [e]
    exact compact_matrix _ _ (e ▸ hb i)
  obtain ⟨σ,hσ⟩ := code_uniform (fun i => (hw i).1) (fun i => (s i).program) π speed
  obtain ⟨r,ρ,hr⟩ := Callback.coded_optimization hd (fun i => code (s i).program)
    (fun i => code_ok (compact i) (s i)) σ hσ
  let I := Σ i, Vec (dim i)
  let S := fun z : I => len z.1+rationalVector z.2
  have hl : Rate S (fun z => len z.1) := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const S 1
  have b := Rate.const S 2
  have c := Rate.const S (rational 1)
  have v := c.add hq
  have u := ((hl.add a).add v).eval ρ
  have w := ((Rate.const S 4).mul ((c.add u).add b)).add (Rate.const S 15)
  have cost := ((((c.add u).bits).add b).add u).add (w.cap.add w)
  obtain ⟨p,hp⟩ := (((hl.add b).add v).add u).add cost
  refine ⟨r,p,fun i hn q => ?_⟩
  obtain ⟨_,m,A,d,e,_⟩ := hw i
  obtain ⟨x,hx,ho,hc⟩ := hr i (Nat.succ_lt_succ hn) (bounded _) ⟨0,hi i⟩ (lift q)
  have he := (Callback.conversion_size hx).trans hc
  have hb := extract_le he
  simp only [separate,hx]
  refine ⟨extract_ok e ho,?_⟩
  have hcost := Nat.add_le_add (Nat.add_le_add_left hc (len i+2+rationalVector (lift q))) hb
  rw [lift_bits] at hcost ⊢
  exact hcost.trans (hp ⟨i,q⟩)

def dispatch (r : Parameters) (L : ℕ) (p : Plan n) (q : Vec n) :=
  let a := if n ≤ 1 then line p q else separate r L p q
  (a.1,n+2+a.2)

theorem family_separation {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P)
    (s : ∀ i, LinearOptimizationSolver (P i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ p : Polynomial ℕ, ∀ i, dim i ≤ 1 ∨ Bornology.IsBounded (P i) →
      ∀ q : Vec (dim i), Separates (P i) q (dispatch r (len i) (s i).program q).1 ∧
      (dispatch r (len i) (s i).program q).2 ≤ p.eval (len i+rationalVector q) := by
  let J := {i : ι // Bornology.IsBounded (P i)}
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hj : IsWellDescribedFamily (fun j : J => len j.val) (fun j => dim j.val)
      (fun j => P j.val) := (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun j => ha j.val⟩
  obtain ⟨r,u,hu⟩ := bounded_separation hj (fun j => j.property)
    (fun j => s j.val) π (fun j => speed j.val)
  obtain ⟨v,hv⟩ := line_uniform h s π speed
  refine ⟨r,Polynomial.X+2+(v+u),fun i hi q => ?_⟩
  have hd := (ha i).1
  simp only [dispatch,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
  split
  · rename_i hn
    obtain ⟨ok,ht⟩ := hv i hn q
    exact ⟨ok,by omega⟩
  · rename_i hn
    obtain ⟨ok,ht⟩ := hu ⟨i,hi.resolve_left hn⟩ (show 0 < dim i by omega) q
    exact ⟨ok,Nat.add_le_add (by omega) (ht.trans (Nat.le_add_left _ _))⟩

end EllipsoidCut.Grid.Homogeneous
