/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackEval

/-! Instruction-level loads and products in the printed column update.
The padding tail and sign-and-magnitude inputs are still host data.
The quadratic comparison is a bound, never the value returned as cost. -/
namespace FlatnessBits.LoadedShear
open Binary Conforti96
open WordShear (width fits)
open StackWords (load load_spec)
open FractionOps (loadCost)
variable {n : ℕ} (U : Change n) (j k : Fin n) (q : ℤ)

def row (x y a : ℤ) : Option (ℤ × ℕ) := do
  let w := width x y a
  let (m,t) ← load w (-1)
  let (v,u) ← load w a
  let (p,r) ← StackProduct.run m v
  let (b,s) ← load w y
  let (z,c) ← StackProduct.run p b
  let (f,d) ← load w x
  let (g,e) ← StackProduct.plus f z
  return (decode g,t+u+r+s+c+d+e)

def ticks (x y a : ℤ) :=
  let w := width x y a
  loadCost w (-1) + loadCost w a + StackProduct.cost w + loadCost w y +
    StackProduct.cost w + loadCost w x + StackProduct.addCost w

theorem row_spec (x y a : ℤ) : row x y a = some (x + -a*y,ticks x y a) := by
  have hw : width x y a = x.natAbs.size + a.natAbs.size + y.natAbs.size + 3 := by
    simp only [width,EncodingSize.integer_eq]; omega
  have hm : (-1 : ℤ).natAbs.size ≤ width x y a := by
    rw [show (-1 : ℤ).natAbs.size = 1 by decide]; omega
  simp only [row,ticks,load_spec _ _ hm,load_spec (width x y a) a (by omega),
    load_spec (width x y a) x (by omega),load_spec (width x y a) y (by omega),
    StackProduct.execution,neg_one_mul,StackProduct.plus_word,decode_word _ _ (fits x y a),
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def cap (t : ℕ) := 16*t*t

theorem cap_id (t : ℕ) : t ≤ cap t := by
  unfold cap
  cases t <;> nlinarith

theorem cap_add (x y : ℕ) : cap x + cap y ≤ cap (x+y) := by
  unfold cap
  nlinarith

theorem row_bound (x y a : ℤ) : ticks x y a ≤ cap (WordShear.ticks (width x y a)) := by
  let w := width x y a
  have hw : w = x.natAbs.size + a.natAbs.size + y.natAbs.size + 3 := by
    simp only [w,width,EncodingSize.integer_eq]; omega
  have ht : ticks x y a = 6*w*w*w + 43*w*w + 70*w + 36 := by
    simp only [ticks,loadCost,show (-1 : ℤ).natAbs.size = 1 by decide,StackProduct.cost,
      StackProduct.perBit,StackProduct.addCost,FrameAdder.budget,doubleCost]
    change 2*w+1+4+(2*w+a.natAbs.size+4)+_+(2*w+y.natAbs.size+4)+_+
      (2*w+x.natAbs.size+4)+_ = _
    unfold w at *
    simp only [width,EncodingSize.integer_eq]
    ring
  rw [ht]
  change _ ≤ cap (WordShear.ticks w)
  simp only [cap,WordShear.ticks,termCost,mulCost,addCost,doubleCost]
  ring_nf
  omega

def run : Option (Change n × ℕ) := do
  if k < j then
    let (v,t) ← FractionValue.tabulate n fun i ↦ row (U i j) (U i k) q
    return (Matrix.of (fun i l ↦ if l = j then v i else U i l),t)
  else none

def cost := ∑ i, ticks (U i j) (U i k) q

theorem execution (h : k < j) :
    run U j k q = some (U * Matrix.transvection k j (-q),cost U j k q) := by
  have ht := FractionValue.tabulate_spec n (fun i ↦ row (U i j) (U i k) q)
    (fun i ↦ U i j + -q * U i k) (fun i ↦ ticks (U i j) (U i k) q)
    (fun i ↦ row_spec _ _ _)
  have he : Matrix.of (fun i l ↦ if l = j then U i j + -q * U i k else U i l) =
      U * Matrix.transvection k j (-q) := by
    ext i l
    by_cases hl : l = j
    · subst l
      simp
    · simp [hl]
  simp only [run,if_pos h,ht,Option.bind_eq_bind,Option.bind_some,he,cost,Option.pure_def]

theorem compared : cost U j k q ≤ cap (WordShear.cost U j k q) := by
  let f (i : Fin n) := WordShear.ticks (width (U i j) (U i k) q)
  have h (s : Finset (Fin n)) : ∑ i ∈ s, cap (f i) ≤ cap (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simp [cap]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (Nat.add_le_add_left ih _).trans (cap_add _ _)
  exact (Finset.sum_le_sum (fun i _ ↦ row_bound (U i j) (U i k) q)).trans (h Finset.univ)

end FlatnessBits.LoadedShear
