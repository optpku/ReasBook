/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelReverse

/-! Threshold queries from page 322. The input separator is opaque.
Only the newly formed inequality is tested here. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque
open scoped Matrix
variable {n m : ℕ}

def above (P : Set (V n)) (c : Vec n) (t : ℚ) :=
  {x ∈ P | (t:ℝ) ≤ realVec c ⬝ᵥ x}

def gate (c : Vec n) (t : ℚ) := addRow (-c) (-t) (.emit .inside)

lemma negVec (c : Vec n) : rationalVector (-c) = rationalVector c := by
  simp [rationalVector_eq_sum]

lemma negDot (c : Vec n) (x : V n) : realVec (-c) ⬝ᵥ x = -(realVec c ⬝ᵥ x) := by
  rw [show realVec (-c) = -realVec c by ext; simp [realVec],neg_dotProduct]

lemma gate_ok (c : Vec n) (t : ℚ) (q : Vec n) :
    Separates {x : V n | (t:ℝ) ≤ realVec c ⬝ᵥ x} q ((gate c t).run q).1.1 := by
  rw [Plan.run_correct]
  simp only [gate,addRow,Plan.eval]
  split
  · rename_i e
    refine ⟨fun x hx => ?_,?_⟩
    · rw [negDot,Rat.cast_neg,neg_le_neg_iff]
      exact hx
    rw [dotProduct_comm,← cast_dot]
    exact_mod_cast e
  · rename_i e
    change (t:ℝ) ≤ realVec c ⬝ᵥ realVec q
    have h : realVec (-c) ⬝ᵥ realVec q ≤ ((-t:ℚ):ℝ) := by
      rw [dotProduct_comm,← cast_dot]
      exact_mod_cast le_of_not_gt e
    rwa [negDot,Rat.cast_neg,neg_le_neg_iff] at h

def query (p : Source n) (c : Vec n) (t : ℚ) (q : Vec n) :=
  let z := (gate c t).run q
  let w := rationalVector c+rational t+z.2+3
  if Axis.inside z.1.1 then
    let a := p.ask q
    (a.1,w+a.2)
  else (z.1.1,w)

def restrict (p : Source n) (c : Vec n) (t : ℚ) : Source n where
  ask := query p c t
  writes := by
    intro q a b e
    simp only [query] at e ⊢
    split at e <;> rename_i he
    · rw [if_pos he]
      exact (p.writes q e).trans (Nat.le_add_left _ _)
    · rw [if_neg he]
      exact (answer_length _ _ e).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

lemma restrict_ok {P : Set (V n)} (p : Source n) (ho : ∀ q, Separates P q (p.ask q).1)
    (c : Vec n) (t : ℚ) (q : Vec n) :
    Separates (above P c t) q ((restrict p c t).ask q).1 := by
  have hg := gate_ok c t q
  simp only [restrict,query]
  cases e : ((gate c t).run q).1.1 <;> rw [e] at hg
  case inside =>
    have hp := ho q
    simp only [Axis.inside,if_true]
    cases he : (p.ask q).1 <;> rw [he] at hp
    case inside => exact ⟨hp,hg⟩
    case cut a b => exact ⟨fun z hz => hp.1 z hz.1,hp.2⟩
    all_goals contradiction
  case cut a b => exact ⟨fun z hz => hg.1 z hz.2,hg.2⟩
  all_goals contradiction

def overhead (Q C T : ℕ) := C+T+(rowOverhead (Q+C+T)+1)+3

lemma restrict_cost (p : Source n) (c : Vec n) (t : ℚ) (q : Vec n) :
    ((restrict p c t).ask q).2 ≤ overhead (rationalVector q) (rationalVector c) (rational t)+(p.ask q).2 := by
  have h := addRow_cost (.emit .inside) (-c) (-t) q
  rw [negVec,Cell.neg_size] at h
  change ((gate c t).run q).2 ≤ rowOverhead _+1 at h
  simp only [restrict,query,overhead]
  split <;> dsimp only <;> omega

lemma description (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Vec n) (t : ℚ) :
    above (rational_matrix_polyhedron A b) c t =
      rational_matrix_polyhedron (Matrix.of (Fin.cons (-c) A)) (Fin.cons (-t) b) := by
  ext x
  simp only [above,Set.mem_setOf_eq,mem_rational_matrix_polyhedron]
  change (∀ i, realVec (A i) ⬝ᵥ x ≤ (b i:ℝ)) ∧ _ ↔
    ∀ i, realVec (Fin.cons (α:=fun _ => Vec n) (-c) (fun j => A j) i) ⬝ᵥ x ≤ ((Fin.cons (α:=fun _ => ℚ) (-t) b i:ℚ):ℝ)
  simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,negDot,Rat.cast_neg,
    neg_le_neg_iff,and_comm]

end EllipsoidCut.Grid.Objective
