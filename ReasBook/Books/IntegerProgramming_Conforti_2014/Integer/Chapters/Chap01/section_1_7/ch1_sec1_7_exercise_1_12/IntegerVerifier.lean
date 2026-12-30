/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.IntegerDual

/-! Actual yes and no checks for integral solvability. The entries in
both tables are normalized rationals. The yes check tests integrality of
every entry and every equality. The no check tests every column pairing
and the pairing with the right-hand side. -/
namespace ChapterOneCheck.LP.IntegerSystem
open EncodingSize Polynomial Matrix RationalLinearSystem

variable {n : ℕ}

def whole (q : ℚ) : Test := (decide (q.den = 1), q.den.size + 1)

def equalRow (a x : Fin n → ℚ) (b : ℚ) : Test :=
  let d := QueryBits.dot a x
  let l := QueryBits.lt d.1 b
  let r := QueryBits.lt b d.1
  (!(l.1 || r.1), d.2+l.2+r.2+2)

def wholeDot (a x : Fin n → ℚ) : Test :=
  let d := QueryBits.dot a x
  let c := whole d.1
  (c.1,d.2+c.2)

lemma equalRow_spec (a x : Fin n → ℚ) (b : ℚ) :
    (equalRow a x b).1 = true ↔ a ⬝ᵥ x = b := by
  simp only [equalRow,Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true,
    QueryBits.lt_iff,not_or,not_lt,QueryBits.dot_eq,dotProduct]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

lemma wholeDot_spec (a x : Fin n → ℚ) :
    (wholeDot a x).1 = true ↔ (a ⬝ᵥ x).den = 1 := by
  simp only [wholeDot,whole,decide_eq_true_eq,QueryBits.dot_eq,dotProduct]

/-- One padded transfer for each dot product. A row or column can be
gathered by scanning the full encoded system once, with binary counters
and a copy of the witness. In particular the transpose does not require
unit-cost access to arbitrarily long entries. -/
def transfer (s : Pack) {k} (x : Fin k → ℚ) :=
  let l := extent s + rationalVector x
  (l+1)*(4*l+6)

def yes (s : Pack) (x : Fin s.n → ℚ) : Test :=
  let a := every fun i => whole (x i)
  let b := every fun i => equalRow (s.sys.A i) x (s.sys.b i)
  (a.1 && b.1, a.2+b.2+(s.sys.m+1)*transfer s x+1)

def no (s : Pack) (y : Fin s.sys.m → ℚ) : Test :=
  let a := every fun j => wholeDot (s.sys.Aᵀ j) y
  let b := wholeDot s.sys.b y
  (a.1 && !b.1, a.2+b.2+(s.n+1)*transfer s y+2)

lemma yes_spec (s : Pack) (x : Fin s.n → ℚ) :
    (yes s x).1 = true ↔ (∀ i, (x i).den = 1) ∧ s.sys.A *ᵥ x = s.sys.b := by
  simp only [yes,Bool.and_eq_true,every_spec,whole,decide_eq_true_eq,equalRow_spec]
  exact and_congr_right fun _ => funext_iff.symm

lemma no_spec (s : Pack) (y : Fin s.sys.m → ℚ) :
    (no s y).1 = true ↔ Separates s y := by
  simp only [no,Bool.and_eq_true,every_spec,Bool.not_eq_true',← Bool.not_eq_true,
    wholeDot_spec,Separates]

lemma yes_sound (s : Pack) (x : Fin s.n → ℚ) (h : (yes s x).1 = true) : Solvable s := by
  obtain ⟨hx,he⟩ := (yes_spec s x).mp h
  apply (hasIntegerSolution_iff ..).mpr
  refine ⟨fun i => (x i).num,?_⟩
  rwa [show (fun i => ((x i).num:ℚ)) = x from funext fun i => (Rat.den_eq_one_iff _).mp (hx i)]

lemma column (s : Pack) (j : Fin s.n) : rationalVector (s.sys.Aᵀ j) ≤ extent s := by
  have h : rationalVector (s.sys.Aᵀ j) ≤ rationalMatrix s.sys.A :=
    Finset.sum_le_sum fun i _ => entry (s.sys.A i) j
  exact h.trans (by unfold extent System.bitsOf; omega)

def cell (t : ℕ) := 3*QueryBits.bound (5*t+3) + 4*t + 6

lemma scalar (q : ℚ) : (whole q).2 ≤ rational q := by simp only [whole,rational]; omega

lemma cells {t : ℕ} (a x : Fin n → ℚ) (ha : rationalVector a ≤ t) (hx : rationalVector x ≤ t) :
    (wholeDot a x).2 ≤ cell t ∧ ∀ b, rational b ≤ t → (equalRow a x b).2 ≤ cell t := by
  have hd := (QueryBits.dot_cost_le a x).trans
    (QueryBits.bound_mono (show rationalVector a + rationalVector x ≤ 5*t+3 by omega))
  have hw := QueryBits.dot_size_le a x
  constructor
  · have := scalar (QueryBits.dot a x).1
    simp only [wholeDot,cell]
    omega
  · intro b hb
    have l := (QueryBits.lt_cost_le (QueryBits.dot a x).1 b).trans
      (QueryBits.bound_mono (show rational (QueryBits.dot a x).1 + rational b ≤ 5*t+3 by omega))
    have r := (QueryBits.lt_cost_le b (QueryBits.dot a x).1).trans
      (QueryBits.bound_mono (show rational b + rational (QueryBits.dot a x).1 ≤ 5*t+3 by omega))
    simp only [equalRow,cell]
    omega

def work (t : ℕ) := (t*(cell t+t+2)+1) + (t*(cell t+t+2)+1) + cell t +
  (t+1)*((t+1)*(4*t+6))+2

lemma cost {t : ℕ} (s : Pack) (hs : extent s ≤ t) :
    (∀ x, extent s + rationalVector x ≤ t → (yes s x).2 ≤ work t) ∧
    (∀ y, extent s + rationalVector y ≤ t → (no s y).2 ≤ work t) := by
  have hm := (size_rows s).trans hs
  have hn := (size_cols s).trans hs
  have hscan {k : ℕ} (p : Fin k → Test) (hk : k ≤ t) (h : ∀ i, (p i).2 ≤ cell t) :
      (every p).2 ≤ t*(cell t+t+2)+1 :=
    (every_cost h).trans (Nat.add_le_add (Nat.mul_le_mul hk
      (Nat.add_le_add (Nat.add_le_add le_rfl ((size_le k).trans hk)) le_rfl)) le_rfl)
  have ht {k a : ℕ} (w : Fin k → ℚ) (ha : a ≤ t) (hw : extent s + rationalVector w ≤ t) :
      (a+1)*transfer s w ≤ (t+1)*((t+1)*(4*t+6)) := by
    unfold transfer
    dsimp only
    gcongr
  constructor
  · intro x hx
    have h₁ := hscan (fun i => whole (x i)) hn (fun i =>
      (scalar _).trans ((entry _ _).trans (by unfold cell; omega)))
    have h₂ := hscan (fun i => equalRow (s.sys.A i) x (s.sys.b i)) hm
      (fun i => (cells _ x ((row s.sys.A i).trans (by unfold extent System.bitsOf at hs; omega))
        (by omega)).2 _ ((size_rhs s i).trans hs))
    have h₃ := ht x hm hx
    simp only [yes,work]
    omega
  · intro y hy
    have h₁ := hscan (fun j => wholeDot (s.sys.Aᵀ j) y) hn
      (fun j => (cells _ y ((column s j).trans hs) (by omega)).1)
    have h₂ := (cells s.sys.b y (t := t) (by unfold extent System.bitsOf at hs; omega) (by omega)).1
    have h₃ := ht y hn hy
    simp only [no,work]
    omega

end ChapterOneCheck.LP.IntegerSystem
