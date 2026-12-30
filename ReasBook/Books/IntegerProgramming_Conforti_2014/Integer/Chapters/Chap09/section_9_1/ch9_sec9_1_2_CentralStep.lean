/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralPreserve

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

abbrev Sq (ι : Type) := Matrix ι ι ℚ
abbrev State (ι : Type) := Sq ι × (ι → ℚ)

noncomputable def col (v : ι → ℚ) : ι → ℝ := fun i => (v i : ℝ)
noncomputable def realMat (B : Sq ι) := B.map (Rat.castHom ℝ)

theorem prod (B C : Sq ι) : realMat (B * C) = realMat B * realMat C := by
  ext i j
  simp [realMat,Matrix.mul_apply]

theorem row (v : ι → ℚ) (B : Sq ι) :
    col (v ᵥ* B) = col v ᵥ* realMat B := by
  ext
  simp [col,realMat,Matrix.vecMul,dotProduct]

theorem norm_sq (u : ι → ℚ) : ((u ⬝ᵥ u : ℚ) : ℝ) = rad (col u) ^ 2 := by
  simp [square,col,dotProduct]

def move (B : Sq ι) (c u : ι → ℚ) :=
  c - (rate (Fintype.card ι) / ceilingRoot (u ⬝ᵥ u)) • (B *ᵥ u)

variable [DecidableEq ι]

def update (u : ι → ℚ) : Sq ι :=
  let s := rate (Fintype.card ι)
  (1 + 4 * s ^ 2) • (1 + (-(s / 4) / (u ⬝ᵥ u)) • Matrix.vecMulVec u u)

def advance (S : State ι) (d : ι → ℚ) : State ι :=
  let u := d ᵥ* S.1
  (S.1 * update u,move S.1 S.2 u)

end FlatnessBits.Central
