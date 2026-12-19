/-
Authors: Yankun Wang
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Sqrt
import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_4_UnitaryGCD

/-! A concrete finite model for the paper's independent uniform integer sample.
`Fin n` is shifted by one, so every sample coordinate lies in `{1,...,n}`.
All averages below are finite, with denominator `n^m`. No distributional or
number-theoretic theorem is assumed in these definitions. -/
namespace Paper

abbrev Sample (m n : ℕ) := Fin m → Fin n

def value {m n : ℕ} (x : Sample m n) (i : Fin m) : ℕ := (x i).val + 1

inductive PairKind where
  | gcd | semi | unitary
  deriving DecidableEq, Repr

noncomputable def pairGCD : PairKind → ℕ → ℕ → ℕ
  | .gcd => Nat.gcd
  | .semi => Nat.gcdSemi
  | .unitary => Nat.gcdUnitary

noncomputable def indicator (kind : PairKind) (l : ℕ) {m n : ℕ}
    (x : Sample m n) (i j : Fin m) : ℝ :=
  if pairGCD kind (value x i) (value x j) = l then 1 else 0

/-- Ordered pairs of distinct sample coordinates, as in the PDF. -/
noncomputable def count (kind : PairKind) (l m n : ℕ) (x : Sample m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then indicator kind l x i j else 0

noncomputable def average {m n : ℕ} (f : Sample m n → ℝ) : ℝ :=
  (∑ x, f x) / (n : ℝ) ^ m

noncomputable def expectation (kind : PairKind) (l m n : ℕ) : ℝ :=
  average (count kind l m n)

noncomputable def variance (kind : PairKind) (l m n : ℕ) : ℝ :=
  average (fun x => (count kind l m n x - expectation kind l m n) ^ 2)

noncomputable def normalized (kind : PairKind) (l m n : ℕ) (x : Sample m n) : ℝ :=
  (count kind l m n x - expectation kind l m n) / Real.sqrt (variance kind l m n)

noncomputable def pairProbability (kind : PairKind) (l n : ℕ) : ℝ :=
  (∑ a : Fin n, ∑ b : Fin n,
    if pairGCD kind (a.val + 1) (b.val + 1) = l then (1 : ℝ) else 0) / (n : ℝ)^2

inductive OverlapKind where
  | sameFirst | chain | sameLast | reverse
  deriving DecidableEq, Repr

noncomputable def overlapProbability (kind : PairKind) (o : OverlapKind) (l n : ℕ) : ℝ :=
  match o with
  | .reverse =>
      (∑ a : Fin n, ∑ b : Fin n,
        if pairGCD kind (a.val+1) (b.val+1) = l ∧
          pairGCD kind (b.val+1) (a.val+1) = l then (1 : ℝ) else 0) / (n : ℝ)^2
  | .sameFirst =>
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if pairGCD kind (a.val+1) (b.val+1) = l ∧
          pairGCD kind (a.val+1) (c.val+1) = l then (1 : ℝ) else 0) / (n : ℝ)^3
  | .chain =>
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if pairGCD kind (a.val+1) (b.val+1) = l ∧
          pairGCD kind (c.val+1) (a.val+1) = l then (1 : ℝ) else 0) / (n : ℝ)^3
  | .sameLast =>
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if pairGCD kind (a.val+1) (b.val+1) = l ∧
          pairGCD kind (c.val+1) (b.val+1) = l then (1 : ℝ) else 0) / (n : ℝ)^3

@[simp] theorem value_pos {m n : ℕ} (x : Sample m n) (i : Fin m) : 0 < value x i := by
  exact Nat.succ_pos _

@[simp] theorem value_le {m n : ℕ} (x : Sample m n) (i : Fin m) : value x i ≤ n := by
  exact Nat.succ_le_of_lt (x i).isLt

@[simp] theorem indicator_sq (kind : PairKind) (l : ℕ) {m n : ℕ}
    (x : Sample m n) (i j : Fin m) : indicator kind l x i j ^ 2 = indicator kind l x i j := by
  by_cases h : pairGCD kind (value x i) (value x j) = l <;> simp [indicator, h]

end Paper
