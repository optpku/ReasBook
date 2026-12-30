/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionExpr
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionOps

/-! Run a rational expression using words of the same width throughout.
Subexpressions need no reduction. Correctness of the sign test follows
from the size of the final unreduced numerator. -/
namespace FlatnessBits.FractionEval
open FractionExpr FractionOps

def eval (w : ℕ) : Expr → Option Pair
  | .lit q => do
    let (a,t) ← load w q.num
    let (b,s) ← load w q.den
    return (a,b,t+s)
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
    simp only [eval,hn,hd,Option.bind_eq_bind,Option.bind_some,charge,num,den]
    rfl
  | add x y hx hy =>
    rw [weight] at h
    simp only [eval,hx (by omega),hy (by omega),Option.bind_eq_bind,Option.bind_some,
      sum_spec,charge,num,den]
  | sub x y hx hy =>
    rw [weight] at h
    have hw : 1 ≤ w := by omega
    simp only [eval,hx (by omega),hy (by omega),Option.bind_eq_bind,Option.bind_some,
      diff_spec w _ _ _ _ _ _ hw,charge,num,den]
  | mul x y hx hy =>
    rw [weight] at h
    simp only [eval,hx (by omega),hy (by omega),Option.bind_eq_bind,Option.bind_some,
      mul_spec,charge,num,den]

theorem decoded (e : Expr) :
    (eval (weight e) e).map (fun p ↦ Rat.divInt (Binary.decode p.1) (Binary.decode p.2.1)) =
      some (val e) := by
  obtain ⟨hn,hd⟩ := fits e
  rw [execution _ _ (le_refl _)]
  simp only [Option.map_some, Binary.decode_word _ _ hn, Binary.decode_word _ _ hd, value]

theorem nonneg (e : Expr) : 0 ≤ num e ↔ 0 ≤ val e := by
  have h := Rat.divInt_le_divInt (a := 0) (c := num e) (by decide : (0 : ℤ) < 1) (den_pos e)
  simpa only [Rat.zero_divInt,value,zero_mul,mul_one] using h.symm

def test (e : Expr) : Option (Bool × ℕ) := do
  let (a,_,t) ← eval (weight e) e
  let (b,u) ← SignBit.test a
  return (b.headD false, t+u)

def steps (e : Expr) := charge (weight e) e + (weight e + 3)

theorem test_spec (e : Expr) :
    test e = some (decide (0 ≤ val e), steps e) := by
  have hs := SignBit.test_word _ _ (fits e).1
  simp only [nonneg] at hs
  simp [test,execution e _ (le_refl _),hs,steps]

end FlatnessBits.FractionEval
