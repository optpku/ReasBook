/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.EquationCost

/-! Construct a chart from the automatic width scan and bound the actual
returned coefficient size by the arithmetic already performed. -/
namespace EllipsoidCut.Grid.Eliminate
open EncodingSize FixedQuery Opaque
open scoped Matrix
variable {n m : ℕ}

open Reduce (readLevel sweep check inspect)

lemma finish_paid {z : ℤ} {v : Option (ℤ × ℤ)} {b : ℚ} (h : (finish z v).1 = some b) :
    rational b ≤ (finish z v).2 := by
  cases v with
  | none => contradiction
  | some a =>
    obtain ⟨i,j⟩ := a
    cases h
    exact Nat.le_add_left _ _

lemma level_paid {E : State n} {a : Vec n} {H : ℕ} {b : ℚ}
    (h : (readLevel E H a).1 = some b) : rational b ≤ (readLevel E H a).2 := by
  simp only [readLevel,post,Grid.restore] at h ⊢
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  exact (finish_paid h).trans (Nat.le_add_left _ _)

lemma check_paid {E : State n} {a : Vec n} {H : ℕ} {b : ℚ}
    (h : (check E H a).1 = some (some b)) : rational b ≤ (check E H a).2 := by
  simp only [check] at h ⊢
  split at h <;> rename_i e
  · contradiction
  · rw [if_neg e]
    exact (level_paid (Option.some.inj h)).trans (Nat.le_add_left _ _)

lemma sweep_paid {E : State n} {H : ℕ} {b : ℚ} {i : Fin n} {l : List (Fin n)}
    (h : (sweep E H l).1 = some (i,some b)) : rational b ≤ (sweep E H l).2 := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [sweep] at h ⊢
    cases e : (check E H (Reduce.axis j)).1 <;> rw [e] at h
    case none => exact (ih h).trans (Nat.le_add_left _ _)
    case some =>
      cases h
      exact (check_paid e).trans (Nat.le_add_left _ _)

def select (r : Parameters) (L : ℕ) (p : Plan (n+1)) : Option (Chart n) × ℕ :=
  let z := inspect r L (direct p)
  let w := z.2+6*(n+1)+3
  match z.1 with
  | (.thin _,some (i,some b)) => (some ⟨i,Reduce.axis i,b⟩,w)
  | _ => (none,w)

lemma select_ok {r : Parameters} {L : ℕ} {p : Plan (n+1)} {P : Set (V (n+1))}
    (hv : ∀ E, (inspect r L (direct p)).1.1 = .thin E → interior P = ∅ ∧
      Reduce.Inspected P E (r.vertex (n+1) L) (List.finRange (n+1)) (inspect r L (direct p)).1.2)
    {h : Chart n} (he : (select r L p).1 = some h) :
    h.Valid P ∧ size h ≤ (select r L p).2 := by
  simp only [select,inspect] at hv he ⊢
  cases e : (Reduce.locate r L (direct p)).1 <;> rw [e] at he hv <;> try contradiction
  case thin E =>
    have hh := (hv E rfl).2
    dsimp only at he hh ⊢
    cases g : (sweep E (r.vertex (n+1) L) (List.finRange (n+1))).1 <;>
      rw [g] at he hh <;> try contradiction
    case some z =>
      obtain ⟨i,_|b⟩ := z
      · contradiction
      · cases he
        have hb := sweep_paid g
        have ha := vec_le (Reduce.axis_small i)
        refine ⟨axis_chart hh,?_⟩
        dsimp only [size]
        omega

lemma select_cost (r : Parameters) (L : ℕ) (p : Plan (n+1)) :
    (select r L p).2 = (inspect r L (direct p)).2+6*(n+1)+3 := by
  simp only [select]
  split <;> rfl

lemma select_uniform {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i+1))}
    (h : IsWellDescribedFamily len (fun i => dim i+1) P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i, 0 < dim i → Bornology.IsBounded (P i) →
      let z := select r (len i) (p i).program
      z.2 ≤ σ.eval (len i) ∧ ∀ h, z.1 = some h → h.Valid (P i) ∧ size h ≤ z.2 := by
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨r,u,hu⟩ := Reduce.family_inspect h p π speed
  refine ⟨r,u+6*Polynomial.X+3,fun i hn hb => ?_⟩
  obtain ⟨_,he,hc⟩ := hu i (Nat.succ_lt_succ hn) hb
  refine ⟨?_,fun _ => select_ok he⟩
  have hw := (hd i).1
  rw [select_cost]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  omega

end EllipsoidCut.Grid.Eliminate
