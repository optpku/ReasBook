/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateDot

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)

variable {ι : Type} [Fintype ι] {l : ℕ}

def moveCap {R : Type} [CommSemiring R] (x : R) :=
  x + (2 * (rateCap x + (6 * normCap x + 7)) + 1 + (1 + x * (x + rowCap x + 1))) + 1

def shapeCap {R : Type} [CommSemiring R] (x : R) :=
  24 + 6 * rateCap x + 2 * normCap x + 2 * rowCap x

theorem rate_le (hk : Fintype.card ι ≤ l) :
    height (rate (Fintype.card ι)) ≤ rateCap l := by
  apply (rate_height _).trans
  unfold rateCap
  omega

theorem move_height (S : State ι) (u : ι → ℚ) (hk : Fintype.card ι ≤ l)
    (hs : Fits S l) (hu : ∀ i, height (u i) ≤ rowCap l) (i : ι) :
    height (move S.1 S.2 u i) ≤ moveCap l := by
  have ha := dot_height (S.1 i) u hk (hs.1 i) hu
  have hr := rate_le hk
  have hn := norm_height hk hu
  have hg := root_height (u ⬝ᵥ u)
  have hv := div_height (rate (Fintype.card ι)) (ceilingRoot (u ⬝ᵥ u))
  rw [move,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec]
  apply (height_sub _ _).trans
  unfold moveCap
  apply Nat.add_le_add_right
  apply Nat.add_le_add (hs.2 i)
  exact (height_mul _ _).trans (Nat.add_le_add (by omega) ha)

variable [DecidableEq ι]

theorem shape_height (u : ι → ℚ) (hk : Fintype.card ι ≤ l)
    (hu : ∀ i, height (u i) ≤ rowCap l) (i j : ι) :
    height (update u i j) ≤ shapeCap l := by
  let s := rate (Fintype.card ι)
  have hs : height s ≤ rateCap l := rate_le hk
  have hn := norm_height hk hu
  have h₁ : height 1 = 1 := by decide
  have h₄ : height 4 = 3 := by decide
  have hi : height ((1 : Sq ι) i j) ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply,h,h₁,show height 0 = 1 by decide]
  have hf : height (1 + 4 * s ^ 2) ≤ 5 + 2 * rateCap l := by
    rw [sq]
    have ha := height_mul s s
    have hb := height_mul 4 (s * s)
    have hc := height_add 1 (4 * (s * s))
    omega
  have hg : height (-(s / 4) / (u ⬝ᵥ u)) ≤ 4 * rateCap l + 15 + 2 * normCap l := by
    have ha := div_height s 4
    have hb := div_height (-(s / 4)) (u ⬝ᵥ u)
    rw [show height (-(s / 4)) = height (s / 4) by simp [height]] at hb
    omega
  simp only [update,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.vecMulVec_apply]
  apply (height_mul _ _).trans
  apply (Nat.add_le_add hf (height_add _ _)).trans
  have ha := height_mul (-(s / 4) / (u ⬝ᵥ u)) (u i * u j)
  have hb := height_mul (u i) (u j)
  have hci := hu i
  have hcj := hu j
  unfold shapeCap
  unfold s at *
  omega

end FlatnessBits.UpdateSize
