/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackProduct
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionEval

namespace FlatnessBits.StackEval
open Binary FractionExpr
open FractionOps (Pair loadCost)
open StackWords (load load_spec)
def sumPair (x y : Pair) : Option Pair := do
  let (d, dx, l) ← StackMask.run true x.2.1
  let (e, dy, m) ← StackMask.run true y.2.1
  let (u, t) ← StackProduct.run x.1 e
  let (v, s) ← StackProduct.run y.1 d
  let (a, r) ← StackProduct.plus u v
  let (b, c) ← StackProduct.run dx dy
  return (a, b, x.2.2 + y.2.2 + (l+m+t+s+r+c))

def diffPair (w : ℕ) (x y : Pair) : Option Pair := do
  let (d, dx, l) ← StackMask.run true x.2.1
  let (e, dy, m) ← StackMask.run true y.2.1
  let (u, t) ← StackProduct.run x.1 e
  let (v, s) ← StackProduct.run y.1 d
  let (neg, k) ← load w (-1)
  let (z, j) ← StackProduct.run v neg
  let (a, r) ← StackProduct.plus u z
  let (b, c) ← StackProduct.run dx dy
  return (a, b, x.2.2 + y.2.2 + (l+m+t+s+k+j+r+c))

def mulPair (x y : Pair) : Option Pair := do
  let (a, t) ← StackProduct.run x.1 y.1
  let (b, s) ← StackProduct.run x.2.1 y.2.1
  return (a, b, x.2.2 + y.2.2 + (t+s))

def sumCost (w : ℕ) := (5 * w + 3) + (5 * w + 3) + StackProduct.cost w + StackProduct.cost w + StackProduct.addCost w + StackProduct.cost w
def diffCost (w : ℕ) :=
  (5 * w + 3) + (5 * w + 3) + StackProduct.cost w + StackProduct.cost w + loadCost w (-1) + StackProduct.cost w + StackProduct.addCost w + StackProduct.cost w
def mulCost (w : ℕ) := StackProduct.cost w + StackProduct.cost w

theorem sum_spec (w : ℕ) (a b c d : ℤ) (t s : ℕ) :
    sumPair (word w a, word w b, t) (word w c, word w d, s) =
      some (word w (a*d+c*b), word w (b*d), t+s+sumCost w) := by
  simp only [sumPair, StackMask.copy, word_length, StackProduct.execution, StackProduct.plus_word, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem diff_spec (w : ℕ) (a b c d : ℤ) (t s : ℕ) (hw : 1 ≤ w) :
    diffPair w (word w a, word w b, t) (word w c, word w d, s) =
      some (word w (a*d+c*b*(-1)), word w (b*d), t+s+diffCost w) := by
  have hl := load_spec w (-1) (by exact hw)
  simp only [diffPair, StackMask.copy, word_length, StackProduct.execution, StackProduct.plus_word, hl, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem mul_spec (w : ℕ) (a b c d : ℤ) (t s : ℕ) :
    mulPair (word w a, word w b, t) (word w c, word w d, s) =
      some (word w (a*c), word w (b*d), t+s+mulCost w) := by
  simp only [mulPair, StackProduct.execution, Option.bind_eq_bind, Option.bind_some]
  rfl

def eval (w : ℕ) : Expr → Option Pair
  | .lit q => do
    let (a, t) ← load w q.num
    let (b, s) ← load w q.den
    return (a, b, t+s)
  | .add x y => do sumPair (← eval w x) (← eval w y)
  | .sub x y => do diffPair w (← eval w x) (← eval w y)
  | .mul x y => do mulPair (← eval w x) (← eval w y)

def charge (w : ℕ) : Expr → ℕ
  | .lit q => loadCost w q.num + loadCost w q.den
  | .add x y => charge w x + charge w y + sumCost w
  | .sub x y => charge w x + charge w y + diffCost w
  | .mul x y => charge w x + charge w y + mulCost w

theorem execution (e : Expr) (w : ℕ) (h : weight e ≤ w) :
    eval w e = some (Binary.word w (num e), Binary.word w (den e), charge w e) := by
  induction e with
  | lit q =>
    rw [weight, EncodingSize.rational_eq] at h
    have hn := load_spec w q.num (by omega)
    have hd := load_spec w q.den (by rw [Int.natAbs_natCast]; omega)
    simp only [eval, hn, hd, Option.bind_eq_bind, Option.bind_some, charge, num, den]
    rfl
  | add x y hx hy =>
    rw [weight] at h
    simp only [eval, hx (by omega), hy (by omega), Option.bind_eq_bind, Option.bind_some,
      sum_spec, charge, num, den]
  | sub x y hx hy =>
    rw [weight] at h
    have hw : 1 ≤ w := by omega
    simp only [eval, hx (by omega), hy (by omega), Option.bind_eq_bind, Option.bind_some,
      diff_spec w _ _ _ _ _ _ hw, charge, num, den]
  | mul x y hx hy =>
    rw [weight] at h
    simp only [eval, hx (by omega), hy (by omega), Option.bind_eq_bind, Option.bind_some,
      mul_spec, charge, num, den]

def test (e : Expr) : Option (Bool × ℕ) := do
  let (a, _, t) ← eval (weight e) e
  let (b, u) ← StackWords.sign a
  return (b.headD false, t+u)

def steps (e : Expr) := charge (weight e) e + (weight e + 3)

theorem test_spec (e : Expr) :
    test e = some (decide (0 ≤ val e), steps e) := by
  have hs := StackWords.sign_word _ _ (fits e).1
  simp only [FractionEval.nonneg] at hs
  simp [test, execution e _ (le_refl _), hs, steps]


theorem additions (w : ℕ) :
    StackProduct.addCost w = FractionOps.plusCost w + 6 * w + 5 := by
  unfold StackProduct.addCost FractionOps.plusCost WordFrame.budget
  omega

theorem relative {w : ℕ} (hw : 0 < w) :
    FractionOps.timesCost w ≤ StackProduct.cost w ∧
    StackProduct.cost w ≤ 3 * FractionOps.timesCost w ∧
    FractionOps.plusCost w ≤ StackProduct.addCost w ∧
    StackProduct.addCost w ≤ 3 * FractionOps.plusCost w := by
  rw [StackProduct.overhead, additions]
  unfold FractionOps.timesCost FractionOps.plusCost WordFrame.budget FrameAdder.budget doubleCost
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  constructor
  · omega
  constructor
  · simp only [Nat.succ_eq_add_one]
    ring_nf
    omega
  · constructor <;> omega

theorem duplicate_bound {w : ℕ} (hw : 0 < w) :
    (5 * w + 3) + (5 * w + 3) + StackProduct.addCost w ≤ 3 * FractionOps.plusCost w := by
  rw [additions]
  unfold FractionOps.plusCost WordFrame.budget FrameAdder.budget
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem comparison (w : ℕ) (hw : 0 < w) (e : Expr) :
    FractionEval.charge w e ≤ charge w e ∧ charge w e ≤ 3 * FractionEval.charge w e := by
  obtain ⟨h, j, f, g⟩ := relative hw
  have extra := duplicate_bound hw
  induction e with
  | lit q => rw [FractionEval.charge, charge]; omega
  | add a b ha hb =>
    rw [FractionEval.charge, charge, sumCost, FractionOps.sumCost]
    omega
  | sub a b ha hb =>
    rw [FractionEval.charge, charge, diffCost, FractionOps.diffCost]
    omega
  | mul a b ha hb =>
    rw [FractionEval.charge, charge, mulCost, FractionOps.mulCost]
    omega

theorem stages (e : Expr) :
    test e = some (decide (0 ≤ val e), steps e) ∧
      FractionEval.steps e ≤ steps e ∧ steps e ≤ 3 * FractionEval.steps e := by
  have h : 0 < weight e := by cases e <;> rw [weight] <;> omega
  have hc := comparison _ h e
  refine ⟨test_spec e, ?_⟩
  rw [FractionEval.steps, steps]
  omega

end FlatnessBits.StackEval

namespace FlatnessBits.StackEval
open FractionExpr

def all : List Expr → Option (Bool × ℕ)
  | [] => some (true, 0)
  | e :: es => do
    let (ok, t) ← test e
    let (rest, u) ← all es
    return (ok && rest, t + u)

theorem all_spec (es : List Expr) :
    all es = some (es.all (fun e ↦ decide (0 ≤ val e)), (es.map steps).sum) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [all, test_spec, ih]

theorem sums {α : Type} {f g : α → ℕ} (h : ∀ a, f a ≤ g a ∧ g a ≤ 3 * f a)
    (xs : List α) :
    (xs.map f).sum ≤ (xs.map g).sum ∧ (xs.map g).sum ≤ 3 * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a
    simp only [List.map_cons, List.sum_cons]
    omega

end FlatnessBits.StackEval
