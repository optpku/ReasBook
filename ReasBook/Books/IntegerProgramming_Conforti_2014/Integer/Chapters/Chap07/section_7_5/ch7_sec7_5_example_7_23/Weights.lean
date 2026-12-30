/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Cost
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.GCongr

/-! Example 7.23. Undirected edges are supplied once, in either orientation.
All scores scan the original edges, so contraction never adds rational weights
to an evolving matrix. A bit mask selects the edges to add. -/
namespace Subtour723
open EncodingSize
variable {n m : ℕ}
abbrev Edges (n m : ℕ) := Fin m → Fin n × Fin n
abbrev Mask (m : ℕ) := Fin m → Bool
abbrev Side (n : ℕ) := Fin n → Bool
abbrev Labels (n : ℕ) := Fin n → Fin n

def coeff (a : Mask m) (i : Fin m) : ℚ := if a i then 1 else 0
def weight (x : Fin m → ℚ) (a : Mask m) := ∑ i, coeff a i * x i

theorem coeff_size (a : Mask m) : rationalVector (coeff a) ≤ m * 4 := by
  unfold rationalVector
  apply le_trans (b := ∑ _i : Fin m, (4 : ℕ))
  · apply Finset.sum_le_sum
    intro i _
    unfold coeff
    split <;> decide
  · simp

theorem mono_weight {x : Fin m → ℚ} (hx : ∀ i, 0 ≤ x i)
    {a b : Mask m} (h : ∀ i, a i → b i) : weight x a ≤ weight x b := by
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : a i
  · simp [coeff, ha, h i ha]
  · simp [coeff, ha]; split <;> simp [hx i]

theorem split_weight {x : Fin m → ℚ} (hx : ∀ i, 0 ≤ x i)
    {a b c : Mask m} (h : ∀ i, a i → b i ∨ c i) :
    weight x a ≤ weight x b + weight x c := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := h i
  have := hx i
  unfold coeff
  split_ifs <;> simp_all

theorem add_weight {x : Fin m → ℚ} (hx : ∀ i, 0 ≤ x i)
    {a b c : Mask m} (h : ∀ i, a i ∨ b i → c i)
    (hd : ∀ i, a i → ¬b i) : weight x a + weight x b ≤ weight x c := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := h i
  have := hd i
  have := hx i
  unfold coeff
  split_ifs <;> simp_all

/-- Padded bit scans, including control and addressing. Vertex labels and loop
counters use at most n+m+2 cells. For each of m edges we read two endpoints,
follow at most n contractions and scan at most n remaining labels per endpoint.
The slots also cover advancing the two Fin indices in a dot product,
reading a side through its contractions, list deletion and writing a side.
The padded schedule uses 64 label operations per index and per record. -/
def scans (n m : ℕ) := (m+1) * (64 * (n+m+2) * (n+m+2))

def lighter (n : ℕ) (x : Fin m → ℚ) (a b : Mask m) : Bool × ℕ :=
  let u := QueryBits.dot (coeff a) x
  let v := QueryBits.dot (coeff b) x
  let r := QueryBits.lt u.1 v.1
  (r.1, scans n m + scans n m + u.2 + v.2 + r.2)

def compareBits (n m l : ℕ) :=
  let s := m * 4 + l
  scans n m + scans n m + QueryBits.bound s + QueryBits.bound s +
    QueryBits.bound ((2*s+3)+(2*s+3))

theorem lighter_iff (n : ℕ) (x : Fin m → ℚ) (a b : Mask m) :
    (lighter n x a b).1 ↔ weight x a < weight x b := by
  simp only [lighter,QueryBits.lt_iff,QueryBits.dot_eq,weight]

theorem lighter_cost (n : ℕ) (x : Fin m → ℚ) (a b : Mask m) :
    (lighter n x a b).2 ≤ compareBits n m (rationalVector x) := by
  have h (c : Mask m) := Nat.add_le_add_right (coeff_size c) (rationalVector x)
  have t (c : Mask m) := (QueryBits.dot_cost_le (coeff c) x).trans (QueryBits.bound_mono (h c))
  have u (c : Mask m) := (QueryBits.dot_size_le (coeff c) x).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h c)) 3)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (t a)) (t b))
    ((QueryBits.lt_cost_le _ _).trans (QueryBits.bound_mono (Nat.add_le_add (u a) (u b))))

def cut (E : Edges n m) (c : Side n) : Mask m :=
  fun i => let e := E i; decide (c e.1 ≠ c e.2)

def relabel (E : Edges n m) (p : Labels n) : Edges n m :=
  fun i => let e := E i; (p e.1,p e.2)

/-- R is the set of labels not yet selected. -/
def touch (R : List (Fin n)) (v a b : Fin n) : Bool :=
  decide ((v = a ∧ b ∉ R) ∨ (v = b ∧ a ∉ R))

def score (E : Edges n m) (R : List (Fin n)) (v : Fin n) : Mask m :=
  fun i => let e := E i; touch R v e.1 e.2

def same (E : Edges n m) (R : List (Fin n)) (c : Side n) (v : Fin n) : Mask m :=
  fun i => score E R v i && !(cut E c i)

def past (E : Edges n m) (R : List (Fin n)) (c : Side n) : Mask m :=
  fun i => cut E c i && decide ((E i).1 ∉ R ∧ (E i).2 ∉ R)

def single (t : Fin n) : Side n := fun v => decide (v = t)

end Subtour723
