/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Optimize

namespace Subtour723
open EncodingSize FixedQuery EllipsoidCut EllipsoidCut.Grid PhaseI
open scoped Matrix
variable {n m : ℕ}

/-- The cost convention of (7.21), including the exact optimum value. -/
def MinimumCost (P : Set (Fin m → ℝ)) (c : Vec m) : Option (Vec m × ℚ) → Prop
  | none => P = ∅
  | some (x,z) => realVec x ∈ P ∧ z = c ⬝ᵥ x ∧
      ∀ y ∈ P, realVec c ⬝ᵥ realVec x ≤ realVec c ⬝ᵥ y

def restore : Axis.Result m → Option (Vec m × ℚ)
  | .finite x z => some (x,-z)
  | _ => none

lemma restore_ok {P : Set (Fin m → ℝ)} (c : Vec m) (a : Axis.Result m × ℕ)
    (h : Solved P (-c) a) : MinimumCost P c (restore a.1) := by
  obtain ⟨ha,hb,_⟩ := h
  cases he : a.1 <;> rw [he] at ha hb
  case empty => exact ha
  case «ray» => contradiction
  case finite x z =>
    obtain ⟨⟨hx,ho⟩,hz⟩ := ha
    refine ⟨hx,by rw [hz,neg_dotProduct,neg_neg],fun y hy => ?_⟩
    have h' := ho y hy
    rw [show realVec (-c) = -realVec c by ext; simp [realVec],
      neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at h'
    exact h'

/-- No user-supplied constants. Negate the cost vector, maximize with
the fixed ellipsoid settings, then negate the returned rational value.
The vector is already written and is returned by reference. -/
def minimize (E : Edges n m) (c : Vec m) : Option (Vec m × ℚ) × ℕ :=
  let a := optimizeMax E (-c)
  (restore a.1, rationalVector c + a.2 + 1 + outputBits a.1)

theorem uniform_minimum_cost :
    ∃ p : Polynomial ℕ, ∀ {n m : ℕ} (E : Edges n m) (c : Vec m),
      MinimumCost (poly E) c (minimize E c).1 ∧
      (minimize E c).2 ≤ p.eval (graphBits n m+rationalVector c) := by
  obtain ⟨p,hp⟩ := uniform_max
  refine ⟨Polynomial.X+p+1+p,?_⟩
  intro n m E c
  obtain ⟨ok,hc⟩ := hp E (-c)
  rw [neg_length] at hc
  refine ⟨restore_ok c _ ok,?_⟩
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_X]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_add_left _ _) hc) le_rfl)
    (ok.2.2.trans hc)

end Subtour723
