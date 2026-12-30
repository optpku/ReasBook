/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm

/-! A clock description is a finite coefficient list, low degree first.
It belongs to the fixed program. Its evaluation by natural arithmetic
is used only to state the specification of the bit program. -/
namespace FlatnessBits.ClockDigits
open Polynomial

def value : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: cs, n => n * value cs n + a

def insert (a : ℕ) : ℕ → List ℕ → List ℕ
  | 0, [] => [a]
  | 0, b :: cs => (b+a) :: cs
  | k+1, [] => 0 :: insert a k []
  | k+1, b :: cs => b :: insert a k cs

theorem inserted (a k : ℕ) (cs : List ℕ) (n : ℕ) :
    value (insert a k cs) n = value cs n + a * n ^ k := by
  induction k generalizing cs with
  | zero => cases cs <;> simp [insert, value, Nat.add_assoc]
  | succ k ih =>
    cases cs <;> simp only [insert, value, ih, pow_succ] <;> ring

theorem extend (p : Polynomial ℕ) (cs : List ℕ) :
    ∃ ds, ∀ n, value ds n = value cs n + p.eval n := by
  induction p using Polynomial.induction_on' generalizing cs with
  | monomial k a =>
    exact ⟨insert a k cs, fun n ↦ by rw [inserted, eval_monomial]⟩
  | add p q hp hq =>
    obtain ⟨bs, hb⟩ := hp cs
    obtain ⟨ds, hd⟩ := hq bs
    exact ⟨ds, fun n ↦ by rw [hd, hb, eval_add, Nat.add_assoc]⟩

theorem represents (p : Polynomial ℕ) :
    ∃ cs, ∀ n, value cs n = p.eval n := by
  obtain ⟨cs, h⟩ := extend p []
  exact ⟨cs, fun n ↦ by rw [h, value, Nat.zero_add]⟩

end FlatnessBits.ClockDigits
