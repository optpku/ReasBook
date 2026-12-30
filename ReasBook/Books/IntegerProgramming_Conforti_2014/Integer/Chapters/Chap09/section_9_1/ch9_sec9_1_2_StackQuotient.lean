/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackFrames
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedQuotient

namespace FlatnessBits.StackQuotient
open ReducedQuotient (Fits finish fits_cross)
open FractionExpr Binary Polynomial
open WordQuotient (width)

def cross (x y : ℚ) : Option FractionOps.Pair := do
  let p ← StackEval.eval (width x y) (.lit x)
  let (a,b,s) ← StackEval.eval (width x y) (.lit y)
  StackEval.mulPair p (b,a,s)

theorem cross_spec (x y : ℚ) :
    cross x y = some (word (width x y) (x.num * y.den),
      word (width x y) (x.den * y.num), StackEval.charge (width x y) (.mul (.lit x) (.lit y))) := by
  have hx : weight (.lit x) ≤ width x y := by unfold width; simp only [weight]; omega
  have hy : weight (.lit y) ≤ width x y := by unfold width; simp only [weight]; omega
  simp only [cross, StackEval.execution _ _ hx, StackEval.execution _ _ hy,
    Option.bind_eq_bind, Option.bind_some, num, den, StackEval.mul_spec]
  rfl

theorem invariant (x y : ℚ) : Fits (cross x y) := by
  rw [cross_spec]
  intro a b t he
  cases he
  exact ⟨_,_,_,rfl,rfl,fits_cross x y⟩

def run (x y : ℚ) := finish (cross x y) (invariant x y)

def cost (x y : ℚ) := StackEval.charge (width x y) (.mul (.lit x) (.lit y)) +
  WordRatio.charge (width x y) (x.num * y.den) (x.den * y.num)

theorem execution (x y : ℚ) : run x y = some (x / y, cost x y) := by
  suffices ∀ h : Fits (cross x y), finish _ h = some (x / y, cost x y) from this (invariant x y)
  rw [cross_spec]
  intro h
  obtain ⟨ha,hb⟩ := fits_cross x y
  rw [finish, WordRatio.execution _ _ _ ha hb, ← Rat.divInt_div_divInt,
    Rat.num_divInt_den, Rat.num_divInt_den]
  rfl

theorem comparison (x y : ℚ) :
    StackFrames.Compared (ReducedQuotient.cost x y) (cost x y) := by
  have h := StackEval.comparison (width x y) (by unfold width; rw [weight]; omega)
    (.mul (.lit x) (.lit y))
  unfold StackFrames.Compared ReducedQuotient.cost cost WordQuotient.cost
  omega

end FlatnessBits.StackQuotient
