/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore

/-! Successful back substitution along a path of the search in Exercise 9.10.
The input size of a path counts the initial point and each retained pair (D,x),
not the intermediate solutions. The trace keeps the actual width and the
number of executed arithmetic instructions at each lift. -/

namespace FlatnessBits.Binary

variable {n k : ℕ}

structure Witness (n : ℕ) where
  point : Fin n → ℤ
  dataSize : ℕ
  trace : List (ℕ × ℕ)

def Witness.seed (z : Fin n → ℤ) : Witness n :=
  ⟨z,EncodingSize.integerVector z,[]⟩

def Witness.ticks (r : Witness n) : ℕ := (r.trace.map Prod.snd).sum

def Witness.extend (r : Witness n) (D : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (x z : Fin (n + 1) → ℤ) (t : ℕ) : Witness (n + 1) :=
  ⟨z,RestoreSize.matrixSize D + EncodingSize.integerVector x + r.dataSize,
    (RestoreSize.inputSize D x r.point,t) :: r.trace⟩

def liftBits (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (x : Fin (n + 1) → ℤ)
    (r : Witness n) : Option (Witness (n + 1)) := do
  let (z,t) ← recover D x r.point
  return r.extend D x z t

inductive Built : {n : ℕ} → Witness n → Prop
  | seed {n : ℕ} (z : Fin n → ℤ) : Built (Witness.seed z)
  | step {n : ℕ} {r : Witness n} (prev : Built r)
      {D : Matrix (Fin (n + 1)) (Fin n) ℤ} {x z : Fin (n + 1) → ℤ} {t : ℕ}
      (actual : recover D x r.point = some (z,t)) : Built (r.extend D x z t)

theorem liftBits_spec (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (x : Fin (n + 1) → ℤ)
    (r : Witness n) :
    liftBits D x r = some (r.extend D x (restore D x r.point)
      (affineCost (n + 1) n (RestoreSize.inputSize D x r.point))) := by
  simp only [liftBits, recover_spec, Option.bind_eq_bind, Option.bind, Option.pure_def]

theorem linear_size (D : Matrix (Fin n) (Fin k) ℤ) (x : Fin n → ℤ) (y : Fin k → ℤ) :
    EncodingSize.integerVector (restore D x y) ≤ n * RestoreSize.inputSize D x y := by
  calc
    _ ≤ ∑ _i : Fin n, RestoreSize.inputSize D x y :=
      Finset.sum_le_sum fun i _ ↦ RestoreSize.coordinate D x y i
    _ = _ := by simp

def widthLimit (n s : ℕ) := n.factorial * s

theorem next_width {r : Witness n}
    (h : EncodingSize.integerVector r.point ≤ widthLimit n r.dataSize)
    (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (x : Fin (n + 1) → ℤ) :
    RestoreSize.inputSize D x r.point ≤
      widthLimit n (RestoreSize.matrixSize D + EncodingSize.integerVector x + r.dataSize) := by
  unfold RestoreSize.inputSize
  rw [widthLimit, Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)) h

theorem Built.size {r : Witness n} (hr : Built r) :
    EncodingSize.integerVector r.point ≤ widthLimit n r.dataSize := by
  induction hr with
  | @seed l z =>
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos l)
  | @step l p _ D x z t actual ih =>
    rw [recover_spec] at actual
    cases actual
    apply (linear_size D x p.point).trans
    simpa only [Witness.extend, widthLimit, Nat.factorial_succ, Nat.mul_assoc] using
      Nat.mul_le_mul_left (l + 1) (next_width ih D x)

theorem Built.depth {r : Witness n} (hr : Built r) : r.trace.length ≤ n := by
  induction hr with
  | seed => exact Nat.zero_le _
  | step _ _ ih => exact Nat.succ_le_succ ih

theorem Built.entries {r : Witness n} (hr : Built r) :
    ∀ e ∈ r.trace, e.1 ≤ widthLimit n r.dataSize ∧ e.2 ≤ n * (n * termCost e.1) := by
  induction hr with
  | seed z => simp [Witness.seed]
  | @step l p prev D x z t actual ih =>
    let s := RestoreSize.matrixSize D + EncodingSize.integerVector x + p.dataSize
    have hs : p.dataSize ≤ s := Nat.le_add_left _ _
    have hw : widthLimit l s ≤ widthLimit (l + 1) s := by
      unfold widthLimit
      rw [Nat.factorial_succ, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      refine ⟨(next_width prev.size D x).trans hw,?_⟩
      rw [recover_spec] at actual
      cases actual
      simp only [affineCost]
      gcongr
      omega
    · obtain ⟨hp,ht⟩ := ih e he
      refine ⟨hp.trans ((Nat.mul_le_mul_left _ hs).trans hw),ht.trans ?_⟩
      gcongr <;> omega

def pathBudget (n s : ℕ) := n * (n * (n * termCost (widthLimit n s)))

theorem Built.total {r : Witness n} (hr : Built r) :
    r.ticks ≤ pathBudget n r.dataSize := by
  let c := n * (n * termCost (widthLimit n r.dataSize))
  have h (e : ℕ × ℕ) (he : e ∈ r.trace) : e.2 ≤ c := by
    obtain ⟨hw,ht⟩ := hr.entries e he
    exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (termCost_mono hw)))
  have bound (xs : List (ℕ × ℕ)) (hx : ∀ e ∈ xs, e.2 ≤ c) :
      (xs.map Prod.snd).sum ≤ xs.length * c := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
      exact Nat.add_le_add (hx a List.mem_cons_self) (ih fun e he ↦ hx e (List.mem_cons_of_mem _ he))
  exact (bound _ h).trans (Nat.mul_le_mul_right c hr.depth)

open Polynomial in
noncomputable def pathPolynomial (n : ℕ) : Polynomial ℕ :=
  C (n * n * n) * (C 8 * (C n.factorial * X)^2 + C 11 * (C n.factorial * X) + C 3)

theorem eval_pathPolynomial (n s : ℕ) : (pathPolynomial n).eval s = pathBudget n s := by
  simp only [pathPolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, pathBudget, widthLimit, termCost_eq, Nat.mul_assoc]

end FlatnessBits.Binary
