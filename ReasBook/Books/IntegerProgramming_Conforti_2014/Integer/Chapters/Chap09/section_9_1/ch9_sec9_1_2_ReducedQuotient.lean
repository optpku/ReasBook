/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordRatio
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordQuotient

/-! Feed the signed cross products directly into word reduction. The
invariant on the product words is proved once and erased during execution. -/
namespace FlatnessBits.ReducedQuotient
open FractionExpr Binary Polynomial
open WordQuotient (width)

def cross (x y : ℚ) : Option FractionOps.Pair := do
  let p ← FractionEval.eval (width x y) (.lit x)
  let (a,b,s) ← FractionEval.eval (width x y) (.lit y)
  FractionOps.mulPair p (b,a,s)

theorem cross_spec (x y : ℚ) :
    cross x y = some (word (width x y) (x.num * y.den),
      word (width x y) (x.den * y.num), WordQuotient.cost x y) := by
  have hx : weight (.lit x) ≤ width x y := by unfold width; simp only [weight]; omega
  have hy : weight (.lit y) ≤ width x y := by unfold width; simp only [weight]; omega
  simp only [cross, FractionEval.execution _ _ hx, FractionEval.execution _ _ hy,
    Option.bind_eq_bind, Option.bind_some, num, den, FractionOps.mul_spec]
  rfl

theorem fits_cross (x y : ℚ) :
    EncodingSize.integer (x.num * y.den) ≤ width x y ∧
    EncodingSize.integer (x.den * y.num) ≤ width x y := by
  obtain ⟨hnx,hdx⟩ := fits (.lit x)
  obtain ⟨hny,hdy⟩ := fits (.lit y)
  simp only [num,den] at hnx hdx hny hdy
  unfold width
  rw [weight]
  constructor <;> exact (RestoreSize.integer_mul _ _).trans (by omega)

def Fits (r : Option FractionOps.Pair) : Prop :=
  ∀ a b t, r = some (a,b,t) → WordRatio.Fits a b

theorem invariant (x y : ℚ) : Fits (cross x y) := by
  rw [cross_spec]
  intro a b t he
  cases he
  exact ⟨_,_,_,rfl,rfl,fits_cross x y⟩

def finish (r : Option FractionOps.Pair) (h : Fits r) : Option (ℚ × ℕ) :=
  match r with
  | none => none
  | some (a,b,t) => do
    let (q,u) ← WordRatio.run a b (h _ _ _ rfl)
    return (q,t+u)

def run (x y : ℚ) := finish (cross x y) (invariant x y)

def cost (x y : ℚ) := WordQuotient.cost x y +
  WordRatio.charge (width x y) (x.num * y.den) (x.den * y.num)

theorem execution (x y : ℚ) : run x y = some (x / y, cost x y) := by
  suffices ∀ h : Fits (cross x y), finish _ h = some (x / y, cost x y) from this (invariant x y)
  rw [cross_spec]
  intro h
  obtain ⟨ha,hb⟩ := fits_cross x y
  rw [finish, WordRatio.execution _ _ _ ha hb, ← Rat.divInt_div_divInt,
    Rat.num_divInt_den, Rat.num_divInt_den]
  rfl

theorem polynomial : ∃ p : Polynomial ℕ, ∀ (x y : ℚ) (s : ℕ),
    EncodingSize.rational x ≤ s → EncodingSize.rational y ≤ s → cost x y ≤ p.eval s := by
  refine ⟨WordPolynomial.limit (2*X+6) + WordRatio.limit.comp (2*X+6),?_⟩
  intro x y s hx hy
  have hw : width x y ≤ 2*s + 6 := by simp only [width,weight]; omega
  simp only [cost, eval_add, eval_comp, WordPolynomial.limit_eval, eval_mul, eval_X, eval_ofNat]
  exact Nat.add_le_add (WordQuotient.cost_le x y s hx hy)
    ((WordRatio.bound _ _ _ (fits_cross x y).2).trans (evalMono _ hw))

end FlatnessBits.ReducedQuotient
