/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.Certificates

/-! Ordinary rational LP maximization. The solver sees only the feasible
system and the objective. In particular it never sees the proposed bound
or the second system whose inclusion is being tested. -/
namespace LPCalls
open ChapterOneCheck EncodingSize Polynomial Matrix

structure Query where
  n : ℕ
  sys : System n
  c : Fin n → ℚ

def Query.bits (q : Query) := q.n.size + q.sys.bitsOf + rationalVector q.c + 2
def region {n : ℕ} (s : System n) := polyhedron_le_set (LP.rm s.A) (LP.rv s.b)
def value (q : Query) (x : Fin q.n → ℝ) := LP.rv q.c ⬝ᵥ x

inductive Reply
  | empty
  | unbounded
  | optimum (v : ℚ)
  deriving Repr

def Reply.bits : Reply → ℕ
  | .optimum v => rational v + 2
  | _ => 2

def Answers (q : Query) : Reply → Prop
  | .empty => ∀ x, x ∉ region q.sys
  | .unbounded => ∀ t : ℝ, ∃ x ∈ region q.sys, t < value q x
  | .optimum v => (∃ x ∈ region q.sys, value q x = v) ∧
      ∀ x ∈ region q.sys, value q x ≤ v

abbrev Solver := Query → Reply × ℕ
def Correct (solve : Solver) := ∀ q, Answers q (solve q).1
def Timed (solve : Solver) (p : Polynomial ℕ) :=
  ∀ q, (solve q).2 + (solve q).1.bits ≤ p.eval q.bits

/-- Separate tallies of calls, solver work and non-solver bits. -/
structure Run where
  yes : Bool
  calls : ℕ
  solver : ℕ
  other : ℕ
  deriving Repr

def Run.total (r : Run) := r.solver + r.other

def combine (a b : Run) (w : ℕ) : Run :=
  ⟨a.yes && b.yes,a.calls+b.calls,a.solver+b.solver,a.other+b.other+w+2⟩

def batch {k} (f : Fin k → Run) (l : List (Fin k)) : Run :=
  l.foldr (fun i z => combine (f i) z k.size) ⟨true,0,0,1⟩

def all {k} (f : Fin k → Run) := batch f (List.finRange k)

lemma all_iff {k} (f : Fin k → Run) :
    (all f).yes = true ↔ ∀ i, (f i).yes = true := by
  have aux (l : List (Fin k)) : (batch f l).yes = true ↔ ∀ i ∈ l, (f i).yes = true := by
    induction l with
    | nil => simp [batch]
    | cons i l ih =>
      change ((f i).yes && (batch f l).yes) = true ↔ _
      simp [ih]
  simpa [all] using aux (List.finRange k)

lemma accounting {k} (f : Fin k → Run) (c : ∀ i, (f i).calls = 1) :
    (all f).calls = k ∧
    (all f).solver = ((List.finRange k).map fun i => (f i).solver).sum ∧
    (all f).other = ((List.finRange k).map fun i => (f i).other + k.size + 2).sum + 1 := by
  have aux (l : List (Fin k)) : (batch f l).calls = l.length ∧
      (batch f l).solver = (l.map fun i => (f i).solver).sum ∧
      (batch f l).other = (l.map fun i => (f i).other + k.size + 2).sum + 1 := by
    induction l with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons i l ih =>
      change (combine (f i) (batch f l) k.size).calls = _ ∧
        (combine (f i) (batch f l) k.size).solver = _ ∧
        (combine (f i) (batch f l) k.size).other = _
      simp only [combine,c,ih.1,ih.2.1,ih.2.2,List.length_cons,List.map_cons,List.sum_cons]
      exact ⟨by omega,trivial,by omega⟩
  simpa only [all,List.length_finRange] using aux (List.finRange k)

lemma all_bounds {k a b} (f : Fin k → Run)
    (h : ∀ i, (f i).solver ≤ a ∧ (f i).other ≤ b) :
    (all f).solver ≤ k*a ∧ (all f).other ≤ k*(b+k.size+2)+1 := by
  have aux (l : List (Fin k)) :
      (batch f l).solver ≤ l.length*a ∧ (batch f l).other ≤ l.length*(b+k.size+2)+1 := by
    induction l with
    | nil => simp [batch]
    | cons i l ih =>
      change (f i).solver + (batch f l).solver ≤ _ ∧
        (f i).other + (batch f l).other + k.size + 2 ≤ _
      rw [List.length_cons,Nat.succ_mul,Nat.succ_mul]
      have := h i
      omega
  simpa only [all,List.length_finRange] using aux (List.finRange k)

def compare (d : ℚ) : Reply → Test
  | .empty => (true,2)
  | .unbounded => (false,2)
  | .optimum v =>
    let r := QueryBits.lt d v
    (!r.1,r.2+3)

lemma compare_spec (q : Query) (d : ℚ) (r : Reply) (h : Answers q r) :
    (compare d r).1 = true ↔ ∀ x ∈ region q.sys, value q x ≤ (d : ℝ) := by
  cases r with
  | empty => exact iff_of_true rfl (fun x hx => False.elim (h x hx))
  | unbounded =>
    obtain ⟨x,hx,e⟩ := h d
    exact iff_of_false (by simp [compare]) (fun g => e.not_ge (g x hx))
  | optimum v =>
    simp only [compare,Bool.not_eq_true',← Bool.not_eq_true, QueryBits.lt_iff,not_lt,
      ← Rat.cast_le (K := ℝ)]
    obtain ⟨⟨x,hx,e⟩,h⟩ := h
    exact ⟨fun hv y hy => (h y hy).trans hv,fun g => e ▸ g x hx⟩

end LPCalls
