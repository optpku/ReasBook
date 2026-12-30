/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordDivision
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GcdRounds
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordZero

/-! Euclidean reduction of two magnitudes. The loop tests the second
word every time, including the final call. No quotient on the host. -/
namespace FlatnessBits.WordGcd
open Binary GcdRounds Polynomial

def loop : ℕ → Bits → Bits → Option (Bits × ℕ)
  | 0, _, _ => none
  | fuel+1, x, y => do
    let (stop,t) ← WordZero.test y
    if stop then return (x,t)
    let (_,r,u) ← WordDivision.run x y
    let (g,v) ← loop fuel y r
    return (g,t+u+v)

def run (x y : Bits) := loop (2*y.length+1) x y

def cost (w a b : ℕ) := rounds a b * (w+3+WordDivision.cost w) + (w+3)

theorem loop_spec (w fuel a b : ℕ) (ha : a.size + 1 ≤ w) (hb : b.size + 1 ≤ w)
    (hf : rounds a b < fuel) :
    loop fuel (word w a) (word w b) =
      some (word w (↑(Nat.gcd a b) : ℤ),cost w a b) := by
  induction fuel generalizing a b with
  | zero => omega
  | succ fuel ih =>
    rw [loop,WordZero.execution w b hb]
    by_cases h : b = 0
    · subst b
      simp [Nat.gcd_zero_right,cost,stop]
    · have hr : (a%b).size + 1 ≤ w := by
        have := Nat.size_le_size (Nat.mod_lt a (Nat.pos_of_ne_zero h)).le
        omega
      rw [step _ _ h] at hf
      have e := ih b (a%b) hb hr (by omega)
      have hg : Nat.gcd a b = Nat.gcd b (a%b) := by
        rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm]
      have hc : cost w a b = w+3+WordDivision.cost w + cost w b (a%b) := by
        rw [cost,step a b h,add_mul,one_mul,cost,add_assoc]
      simp only [Option.bind_eq_bind, Option.bind_some,decide_eq_true_eq,if_neg h,
        WordDivision.execution w a b ha hb h,e,hg,hc]
      rfl

theorem execution (w a b : ℕ) (ha : a.size + 1 ≤ w) (hb : b.size + 1 ≤ w) :
    run (word w a) (word w b) = some (word w (↑(Nat.gcd a b) : ℤ),cost w a b) := by
  rw [run,word_length]
  exact loop_spec _ _ _ _ ha hb (by have := bound a b; omega)

noncomputable def division : Polynomial ℕ :=
  (2*X+2) + (2*X+4 + X*((2*X+2) + ((3*X+3)+(3*X*X+4*X+2)) + (X+3)))

theorem division_eval (w : ℕ) : division.eval w = WordDivision.cost w := by
  simp only [division,eval_add,eval_mul,eval_X,eval_ofNat,WordDivision.cost,
    WordMagnitude.negCost,FractionOps.loadCost,DivisionDigit.cost,Binary.doubleCost,
    FractionOps.plusCost,WordFrame.budget,FrameAdder.budget]
  simp

noncomputable def limit : Polynomial ℕ := 2*X*(X+3+division)+(X+3)

theorem bound_word (w a b : ℕ) (hb : b.size + 1 ≤ w) :
    cost w a b ≤ limit.eval w := by
  simp only [limit,eval_add,eval_mul,eval_X,eval_ofNat,division_eval,cost]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ((bound a b).trans (by omega))) _

end FlatnessBits.WordGcd
