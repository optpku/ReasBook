/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_12.ch4_sec4_12_exercise_4_8
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_11

/-! Exercise 4.8. Eager version of the row/triple test. Both empty
dimensions bypass all loops, including enumeration of row indices.
On binary input three addressed bit reads can be implemented using
three full scans with padded counters. -/
namespace Consecutive48
open ChapterOneCheck Polynomial
variable {m n : ℕ}

def bits (m n : ℕ) := m.size + n.size + 2 + m*n
def probe (t : ℕ) := 3*((t+1)*(4*t+6))+3*(t+1)+8

def test (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j l k : Fin n) : Bool :=
  let a := decide (A i j = 1)
  let b := decide (A i l = 1)
  let c := decide (A i k = 1)
  !(decide (j < l) && a && b && decide (j ≤ k) && decide (k ≤ l)) || c

def run (A : Matrix (Fin m) (Fin n) ℤ) : Test :=
  let t := bits m n
  if m = 0 ∨ n = 0 then (true,t+2) else
    let z := every fun i => every fun j => every fun l => every fun k =>
      (test A i j l k,probe t)
    (z.1,z.2+t+2)

theorem correct (A : Matrix (Fin m) (Fin n) ℤ) :
    (run A).1 = true ↔ A.HasConsecutiveOnesProperty := by
  unfold run
  dsimp only
  split
  next h =>
    refine iff_of_true rfl ?_
    intro i j
    have := i.isLt
    have := j.isLt
    omega
  · simp only [every_spec]
    constructor
    · intro h i j l jl a b k lo hi
      simpa [test,jl,a,b,lo,hi] using h i j l k
    · intro h i j l k
      by_cases e : j < l ∧ A i j = 1 ∧ A i l = 1 ∧ j ≤ k ∧ k ≤ l
      · obtain ⟨jl,a,b,lo,hi⟩ := e
        simp [test,h i j l jl a b k lo hi]
      · simp [test]; push Not at e; grind

theorem same_answer (A : Matrix (Fin m) (Fin n) ℤ) :
    (run A).1 = A.consecutiveOnesTest := by
  exact Bool.eq_iff_iff.mpr ((correct A).trans A.consecutiveOnesTest_spec.symm)

def loop (n c : ℕ) := n*(c+n.size+2)+1

lemma every_exact {k : ℕ} {f : Fin k → Test} {c : ℕ} (h : ∀ i, (f i).2 = c) :
    (every f).2 = loop k c := by
  have aux (l : List (Fin k)) : (scan f l).2 = l.length*(c+k.size+2)+1 := by
    induction l with
    | nil => simp [scan]
    | cons i l ih =>
      change (f i).2+k.size+2+(scan f l).2 = _
      rw [h,ih,List.length_cons,Nat.succ_mul]; omega
  simpa only [every,loop,List.length_finRange] using aux (List.finRange k)

def control (m n : ℕ) :=
  (if m = 0 ∨ n = 0 then 0 else loop m (loop n (loop n (loop n 0)))) + bits m n + 2

/-- The old monomial is now exactly the number of charged leaf visits.
Index scans, final conjunctions and dimension handling are additional. -/
theorem exact_time (A : Matrix (Fin m) (Fin n) ℤ) :
    (run A).2 = control m n + consecutiveOnesTestOperationCount m n * probe (bits m n) := by
  unfold run control
  dsimp only
  split
  next e => rcases e with rfl|rfl <;> simp [consecutiveOnesTestOperationCount]
  · rw [every_exact (c := loop n (loop n (loop n (probe (bits m n))))) (fun _ =>
      every_exact fun _ => every_exact fun _ => every_exact fun _ => rfl)]
    unfold loop consecutiveOnesTestOperationCount
    ring

noncomputable def limit : Polynomial ℕ :=
  let step := fun c => X*(c+X+2)+1
  step (step (step (step 0))) + X + 2 + X*X^3*(3*((X+1)*(4*X+6))+3*(X+1)+8)

lemma dims (h : ¬(m = 0 ∨ n = 0)) : m ≤ bits m n ∧ n ≤ bits m n := by
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  unfold bits
  exact ⟨(Nat.le_mul_of_pos_right _ hn).trans (Nat.le_add_left ..),
    (Nat.le_mul_of_pos_left _ hm).trans (Nat.le_add_left ..)⟩

theorem cost (A : Matrix (Fin m) (Fin n) ℤ) : (run A).2 ≤ limit.eval (bits m n) := by
  rw [exact_time]
  simp only [limit,eval_add,eval_mul,eval_pow,eval_X,eval_zero,eval_one,eval_ofNat]
  unfold control consecutiveOnesTestOperationCount
  split
  next e =>
    have h : m*n^3 = 0 := by rcases e with rfl|rfl <;> simp
    rw [h,zero_mul]
    omega
  next e =>
    obtain ⟨hm,hn⟩ := dims e
    have := (ChapterOneCheck.size_le n).trans hn
    have := (ChapterOneCheck.size_le m).trans hm
    unfold loop probe
    gcongr

structure Input where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin n) ℤ
  binary : IsZeroOneMatrix A

noncomputable def tester : PolynomialTimeMap Input Bool (fun i => bits i.m i.n) (fun _ => 1) where
  toFun i := (run i.A).1
  runtime i := (run i.A).2
  timeBound := limit
  runtime_le i := cost i.A
  outputSizeBound := 1
  outputSize_le _ := by simp

theorem exercise_4_8 (i : Input) :
    (tester.toFun i = true ↔ i.A.HasConsecutiveOnesProperty) ∧
    tester.runtime i ≤ limit.eval (bits i.m i.n) ∧
    (tester.toFun i = true → i.A.IsTotallyUnimodular) :=
  ⟨correct _,cost _,fun h =>
    i.A.isTotallyUnimodular_of_isZeroOne_of_hasConsecutiveOnesProperty i.binary ((correct _).mp h)⟩

end Consecutive48
