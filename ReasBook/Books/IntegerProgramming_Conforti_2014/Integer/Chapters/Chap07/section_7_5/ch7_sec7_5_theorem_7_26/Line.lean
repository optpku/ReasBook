/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Polar

/-! Reverse reduction in dimensions zero and one. No interior or boundedness
assumption is needed, and the empty system of points is allowed. -/
namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n : ℕ}

def side (p : FixedQuery.Plan n) (q a : Vec n) : Option (Vec n × ℚ) × ℕ :=
  let r := p.run a
  let w := r.2+rationalVector a+2
  match r.1.1 with
  | .infeasible => (some (0,-1),w+2*n+3)
  | .vertex _ =>
    let z := QueryBits.dot q a
    let t := QueryBits.lt r.1.2 z.1
    if t.1 then (some (a,r.1.2),w+z.2+t.2+rationalVector a+rational r.1.2)
    else (none,w+z.2+t.2)
  | _ => (none,w)

def sideCost (n Q A U : ℕ) :=
  U+A+2 + 2*n+3 + QueryBits.bound (Q+A) + QueryBits.bound (U+(2*(Q+A)+3)) + A+U

lemma side_le (p : FixedQuery.Plan n) (q a : Vec n) {U A : ℕ}
    (ha : rationalVector a ≤ A) (hu : (p.run a).2 ≤ U) :
    (side p q a).2 ≤ sideCost n (rationalVector q) A U := by
  simp only [side,sideCost]
  cases h : (p.run a).1.1 with
  | vertex x =>
    have hw : rational (p.run a).1.2 ≤ U :=
      (Nat.le_add_left _ _).trans ((vertex_size_le p a x h).trans hu)
    have hl := Nat.add_le_add_left ha (rationalVector q)
    have hd := (QueryBits.dot_cost_le q a).trans (QueryBits.bound_mono hl)
    have hx := (QueryBits.dot_size_le q a).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)
    have hc := (QueryBits.lt_cost_le (p.run a).1.2 (QueryBits.dot q a).1).trans
      (QueryBits.bound_mono (Nat.add_le_add hw hx))
    dsimp only
    split <;> dsimp only <;> omega
  | _ => dsimp only; omega

lemma side_spec {P : Set (V n)} (s : LinearOptimizationSolver P) (q a : Vec n) :
    match (side s.program q a).1 with
    | some (u,b) => FixedQuery.Separates P q (.cut u b)
    | none => ∃ y ∈ P, FixedQuery.realVec a ⬝ᵥ FixedQuery.realVec q ≤ FixedQuery.realVec a ⬝ᵥ y := by
  have h := s.correct a
  simp only [side,FixedQuery.Plan.run_correct]
  cases e : s.program.eval a <;> rw [e] at h
  case infeasible =>
    change P = ∅ at h
    simp [FixedQuery.Separates,h,FixedQuery.realVec,dotProduct]
  case unbounded =>
    obtain ⟨y,hy,hm⟩ := h (a ⬝ᵥ q)
    exact ⟨y,hy,by rwa [← FixedQuery.cast_dot]⟩
  case vertex x =>
    simp only [FixedQuery.answerValue,QueryBits.lt_iff,QueryBits.dot_eq]
    by_cases ht : a ⬝ᵥ x < ∑ i, q i * a i
    · rw [if_pos ht]
      refine ⟨fun z hz => (h.2 z hz).trans_eq (FixedQuery.cast_dot _ _).symm,?_⟩
      rw [← FixedQuery.cast_dot,dotProduct_comm a q]
      exact_mod_cast ht
    · rw [if_neg ht]
      refine ⟨FixedQuery.realVec x,h.1,?_⟩
      rw [← FixedQuery.cast_dot,← FixedQuery.cast_dot,dotProduct_comm a q]
      exact_mod_cast le_of_not_gt ht
  all_goals contradiction

def line (p : FixedQuery.Plan n) (q : Vec n) : FixedQuery.Action n × ℕ :=
  let lo := side p q (fun _ => -1)
  let hi := side p q (fun _ => 1)
  let answer := match lo.1.orElse (fun _ => hi.1) with
    | none => FixedQuery.Action.inside
    | some (a,b) => .cut a b
  (answer,lo.2+hi.2+2)

theorem line_spec {m : ℕ} {P : Set (V n)} (hn : n ≤ 1)
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} (e : P = rational_matrix_polyhedron A b)
    (s : LinearOptimizationSolver P) (q : Vec n) :
    FixedQuery.Separates P q (line s.program q).1 := by
  have lo := side_spec s q (fun _ => -1)
  have hi := side_spec s q (fun _ => 1)
  simp only [line]
  cases he : (side s.program q (fun _ => -1)).1 with
  | some p =>
    obtain ⟨u,r⟩ := p
    rw [he] at lo
    exact lo
  | none =>
    rw [he] at lo
    cases hf : (side s.program q (fun _ => 1)).1 with
    | some p =>
      obtain ⟨u,r⟩ := p
      rw [hf] at hi
      exact hi
    | none =>
      rw [hf] at hi
      obtain ⟨x,hx,hx'⟩ := lo
      obtain ⟨y,hy,hy'⟩ := hi
      change FixedQuery.realVec q ∈ P
      rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
      · rwa [show FixedQuery.realVec q = x by ext i; exact Fin.elim0 i]
      · rw [e] at hx hy ⊢
        apply (mem_rational_matrix_polyhedron _ _ _).mpr
        intro i
        have h1 := (mem_rational_matrix_polyhedron A b x).mp hx i
        have h2 := (mem_rational_matrix_polyhedron A b y).mp hy i
        simp [Matrix.mulVec,dotProduct,FixedQuery.realVec] at hx' hy' h1 h2 ⊢
        rcases le_total 0 (A i 0:ℝ) with hp | hp
        · exact (mul_le_mul_of_nonneg_left hy' hp).trans h2
        · exact (mul_le_mul_of_nonpos_left hx' hp).trans h1

theorem line_uniform {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (s : ∀ i, LinearOptimizationSolver (P i))
    (π : Polynomial ℕ)
    (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ p : Polynomial ℕ, ∀ i, dim i ≤ 1 → ∀ q : Vec (dim i),
      FixedQuery.Separates (P i) q (line (s i).program q).1 ∧
      (line (s i).program q).2 ≤ p.eval (len i+rationalVector q) := by
  obtain ⟨_,hh⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  let I := Σ i, Vec (dim i)
  let S := fun x : I => len x.1 + rationalVector x.2
  have hn : Rate S (fun x => dim x.1) :=
    Rate.small fun x => (hh x.1).1.trans (Nat.le_add_right _ _)
  have hl : Rate S (fun x => len x.1) := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S (fun x => rationalVector x.2) := Rate.small fun _ => Nat.le_add_left _ _
  have c2 := Rate.const S 2
  have c3 := Rate.const S 3
  have ha := hn.mul c3
  have hu := (hl.add ha).eval π
  have d := hq.add ha
  have w := ((((hu.add ha).add c2).add (c2.mul hn)).add c3).add d.bits
  have r := ((w.add (hu.add ((c2.mul d).add c3)).bits).add ha).add hu
  obtain ⟨p,hp⟩ := (r.add r).add c2
  refine ⟨p,fun i hi q => ?_⟩
  obtain ⟨_,m,A,b,e,_⟩ := hh i
  have bound (a : Vec (dim i)) (ha : rationalVector a ≤ dim i*3) :=
    side_le (s i).program q a ha ((speed i a).trans (poly_mono π (Nat.add_le_add_left ha _)))
  have hlo := bound (fun _ => -1) (vec_le (fun _ => by decide))
  have hhi := bound (fun _ => 1) (vec_le (fun _ => by decide))
  exact ⟨line_spec hi e (s i) q,(Nat.add_le_add_right (Nat.add_le_add hlo hhi) 2).trans
    (hp ⟨i,q⟩)⟩

end EllipsoidCut.Grid
