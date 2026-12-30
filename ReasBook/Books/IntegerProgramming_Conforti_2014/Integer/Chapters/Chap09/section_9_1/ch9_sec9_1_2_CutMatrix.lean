/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutPair

namespace FlatnessBits.CutMatrix
open Binary BitRoutine RowArithmetic
attribute [local irreducible] mul RowDigit.add
variable {n : ℕ} {s : Bits}

abbrev Code (n : ℕ) := Fin n → Fin n → BitRoutine

def total (f : Fin n → BitRoutine) : List (Fin n) → BitRoutine
  | [] => constInt 0
  | i::is => RowDigit.add (f i) (total f is)

theorem summed (f : Fin n → BitRoutine) (g : Fin n → ℤ)
    (h : ∀ i, (f i).Emits s (integer (g i))) (is : List (Fin n)) :
    (total f is).Emits s (integer ((is.map g).sum)) := by
  induction is with
  | nil => exact constant 0 _
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons]
    exact RowDigit.sum (h i) ih

def dot (f : Fin n → BitRoutine) := total f (List.finRange n)

theorem aggregate (f : Fin n → BitRoutine) (g : Fin n → ℤ)
    (h : ∀ i, (f i).Emits s (integer (g i))) : (dot f).Emits s (integer (∑ i, g i)) := by
  simpa only [← List.ofFn_eq_map,List.sum_ofFn,dot] using summed f g h (List.finRange n)

def Produces (c : Code n) (s : Bits) (M : Matrix (Fin n) (Fin n) ℤ) :=
  ∀ i j, (c i j).Emits s (integer (M i j))

def product (a b : Code n) : Code n := fun i j => dot (fun k => mul (a i k) (b k j))

theorem product_ok {a b : Code n} {M N : Matrix (Fin n) (Fin n) ℤ}
    (ha : Produces a s M) (hb : Produces b s N) : Produces (product a b) s (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact aggregate _ _ (fun k => multiplied (ha i k) (hb k j))

def tail (a : Code n) : Code (n+1) :=
  Fin.cons (Fin.cons (constInt 1) (fun _ => constInt 0))
    (fun i => Fin.cons (constInt 0) (a i))

theorem tail_ok {a : Code n} {M : Matrix (Fin n) (Fin n) ℤ} (ha : Produces a s M) :
    Produces (tail a) s (liftTailMatrix M) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [tail,liftTailMatrix,Fin.cons_zero,Fin.cons_succ]
  · exact constant _ _
  · exact constant _ _
  · exact constant _ _
  · exact ha _ _

def head (a : Code 2) : Code (n+2) :=
  Fin.cons (Fin.cons (a 0 0) (Fin.cons (a 0 1) (fun _ => constInt 0)))
    (Fin.cons (Fin.cons (a 1 0) (Fin.cons (a 1 1) (fun _ => constInt 0)))
      (fun i => Fin.cons (constInt 0) (Fin.cons (constInt 0)
        (fun j => constInt (if i = j then 1 else 0)))))

theorem head_ok {a : Code 2} {M : Matrix (Fin 2) (Fin 2) ℤ} (ha : Produces a s M) :
    Produces (head (n := n) a) s (liftHeadMatrix M) := by
  intro i j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) j <;>
    simp only [head,liftHeadMatrix,Fin.cons_zero,Fin.cons_succ] <;>
    first | exact constant _ _ | exact ha _ _

end FlatnessBits.CutMatrix
