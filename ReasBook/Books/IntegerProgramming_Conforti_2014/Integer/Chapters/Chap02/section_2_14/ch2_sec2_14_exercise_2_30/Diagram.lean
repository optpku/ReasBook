/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_30.Totals

/-! Exercise 2.30, printed p. 82. Columns read from top to bottom,
rows from left to right. Each picture below is in row-major order. -/
namespace Crucipixel.Page95
open Search

def rowHints : Clues := [[4, 1, 2], [3, 1], [1, 3, 2], [1, 1, 1, 2], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 4], [1, 3], [1, 4, 2], [2, 2]]
def colHints : Clues := [[1, 1, 3], [1, 1, 1], [1, 1, 1], [1, 2, 1], [3, 3], [3, 2, 3], [3, 4], [1, 1], [1, 2, 1, 2], [6, 2]]

abbrev R : Fin 10 → List ℕ := rowHints.get
abbrev C : Fin 10 → List ℕ := colHints.get
abbrev Square := Grid 10 10

def pic1 : Picture :=
  [[1, 1, 1, 1, 0, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 1, 1, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 1, 1, 0, 1, 1],
   [0, 1, 0, 0, 1, 0, 1, 0, 1, 1],
   [1, 0, 0, 1, 0, 1, 0, 0, 0, 1],
   [0, 1, 0, 1, 0, 1, 0, 0, 0, 1],
   [1, 0, 1, 0, 1, 0, 1, 1, 1, 1],
   [1, 0, 0, 0, 1, 1, 1, 0, 0, 0],
   [1, 0, 0, 1, 1, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 1, 0, 1, 1]]

def pic2 : Picture :=
  [[1, 1, 1, 1, 0, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 1, 1, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 1, 1, 0, 1, 1],
   [1, 0, 0, 0, 1, 0, 1, 0, 1, 1],
   [0, 1, 0, 1, 0, 1, 0, 0, 0, 1],
   [1, 0, 0, 1, 0, 1, 0, 0, 0, 1],
   [1, 0, 1, 0, 1, 0, 1, 1, 1, 1],
   [1, 0, 0, 0, 1, 1, 1, 0, 0, 0],
   [0, 1, 0, 1, 1, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 1, 0, 1, 1]]

def pic3 : Picture :=
  [[1, 1, 1, 1, 0, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 1, 1, 1, 0, 0, 1],
   [0, 1, 0, 0, 1, 1, 1, 0, 1, 1],
   [0, 0, 1, 0, 1, 0, 1, 0, 1, 1],
   [1, 0, 0, 1, 0, 1, 0, 0, 0, 1],
   [0, 1, 0, 1, 0, 1, 0, 0, 0, 1],
   [1, 0, 1, 0, 1, 0, 1, 1, 1, 1],
   [1, 0, 0, 0, 1, 1, 1, 0, 0, 0],
   [1, 0, 0, 1, 1, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 1, 0, 1, 1]]

def pic4 : Picture :=
  [[1, 1, 1, 1, 0, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 1, 1, 1, 0, 0, 1],
   [1, 0, 0, 0, 1, 1, 1, 0, 1, 1],
   [0, 0, 1, 0, 1, 0, 1, 0, 1, 1],
   [0, 1, 0, 1, 0, 1, 0, 0, 0, 1],
   [1, 0, 0, 1, 0, 1, 0, 0, 0, 1],
   [1, 0, 1, 0, 1, 0, 1, 1, 1, 1],
   [1, 0, 0, 0, 1, 1, 1, 0, 0, 0],
   [0, 1, 0, 1, 1, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 1, 0, 1, 1]]


def pictures : List Picture := [pic1,pic2,pic3,pic4]
def grids := pictures.map (load 10 10)

theorem listed : pictures.length = 4 ∧ pictures.Nodup := by decide +kernel

theorem checked : pictures.all (fun a =>
    read (load 10 10 a) == a && valid R C (load 10 10 a)) = true := by decide +kernel

theorem witness {a} (ha : a ∈ pictures) :
    read (load 10 10 a) = a ∧ solution R C (load 10 10 a) := by
  have e := List.all_eq_true.mp checked a ha
  simpa only [Bool.and_eq_true,beq_iff_eq,valid_iff] using e

theorem first : model R C (load 10 10 pic1) :=
  (exercise_2_30 ..).mpr (witness (a := pic1) (by simp [pictures])).2

theorem two : ∃ x y, solution R C x ∧ solution R C y ∧ x ≠ y := by
  have h := witness (a := pic1) (by simp [pictures])
  have k := witness (a := pic2) (by simp [pictures])
  exact ⟨_,_,h.2,k.2,fun e => (by decide +kernel : pic1 ≠ pic2)
    (h.1.symm.trans ((congrArg read e).trans k.1))⟩

theorem solver_multiple : ∃ a b, play rowHints colHints = .multiple a b :=
  (multiple_iff ..).mpr two

theorem no_unique (a : Picture) : verify rowHints colHints a = false := by
  obtain ⟨b,c,e⟩ := solver_multiple
  exact Bool.eq_false_iff.mpr fun h => by
    have h' := (single_iff ..).mpr h
    exact Report.noConfusion (e.symm.trans h')

end Crucipixel.Page95
