/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordScale
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordBounded

/-! Check an individual proposed rounding with no a priori domain
assumption. Include scaling and boundedness in the observed arithmetic
subtotal, charging only the tests actually reached. -/
namespace FlatnessBits.WordChecked
open FlatnessGeometry FractionExpr
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Shape n) (a : Fin n → ℚ)

def run : Option (Bool × ℕ) := do
  let (unit,t) ← DetSign.test (DetExpr.expr C)
  if !unit then return (false,t)
  let (D,w) ← WordScale.run C
  let (inner,u) ← FractionCost.run (DetInner.rows A b D a)
  if !inner then return (false,t+u+w)
  let (bounded,r) ← WordBounded.check A b
  if !bounded then return (false,t+u+w+r)
  let (outer,v) ← DetOuter.test A b C a
  return (outer,t+u+v+w+r)

def overhead :=
  if C.det ≠ 0 then
    if InnerTest.check A b (innerMatrix C) a then WordScale.cost C + WordBounded.cost A b
    else WordScale.cost C
  else 0

def cost := DetSandwich.subtotal A b C a + overhead A b C a

theorem execution : run A b C a = some (ExactRounding.check A b C a,cost A b C a) := by
  by_cases hc : C.det ≠ 0
  · have h : (DetInner.rows A b (innerMatrix C) a).all (fun e ↦ decide (0 ≤ val e)) =
        InnerTest.check A b (innerMatrix C) a :=
      Bool.eq_iff_iff.mpr (DetInner.rows_spec A b _ a
        (innerMatrix_nonsingular (isUnit_iff_ne_zero.mpr hc)))
    cases hb : BoundedTest.check A b <;> cases hi : InnerTest.check A b (innerMatrix C) a <;>
      simp only [run,DetSign.execution,DetExpr.expr_val,if_pos hc,decide_eq_true hc,
        Option.bind_eq_bind,Option.bind_some,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        if_false,if_true,WordScale.execution,FractionCost.execution,h,hi,WordBounded.execution,
        hb,DetOuter.execution,ExactRounding.check,cost,overhead,DetSandwich.subtotal,
        DetSandwich.innerRows,Bool.true_and,Bool.false_and,pure,add_assoc]
  · simp [run,DetSign.execution,DetExpr.expr_val,hc,cost,overhead,
      DetSandwich.subtotal,ExactRounding.check]

theorem correct : (∃ t, run A b C a = some (true,t)) ↔
    IsUnit C.det ∧ E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E C a := by
  rw [execution,← ExactRounding.check_iff]
  simp

theorem certified (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ) (D : Shape d) (x : Fin d → ℚ),
    ∃ t, run U v D x = some (ExactRounding.check U v D x,t) ∧
      t ≤ p.eval ((system U v).length + (system D x).length) := by
  obtain ⟨p,hp⟩ := DetPolynomial.certified d
  refine ⟨p + (WordScale.envelope d + WordBounded.envelope d),?_⟩
  intro r U v D x
  obtain ⟨t,he,ht⟩ := hp U v D x
  rw [DetSandwich.execution,Option.some.injEq,Prod.mk.injEq] at he
  refine ⟨_,execution U v D x,?_⟩
  rw [cost,Polynomial.eval_add,Polynomial.eval_add,he.2]
  have hs := (WordScale.bound D x).trans (evalMono _ ((size_bounds D x).1.trans
    (Nat.le_add_left _ (system U v).length)))
  have hb := (WordBounded.bound U v).trans (evalMono _ ((size_bounds U v).1.trans
    (Nat.le_add_right _ (system D x).length)))
  refine Nat.add_le_add ht (le_trans ?_ (Nat.add_le_add hs hb))
  unfold overhead
  split_ifs <;> omega

end FlatnessBits.WordChecked
