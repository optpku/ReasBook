/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateHeight

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)

variable {ι : Type}

theorem partial_sum (x : ι → ℚ) (s : Finset ι) {H : ℕ} (hx : ∀ i, height (x i) ≤ H) :
    height (∑ i ∈ s, x i) ≤ 1 + s.card * (H + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,show height 0 = 1 by decide]; simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    apply (height_add _ _).trans
    have := hx i
    omega

variable [Fintype ι]

theorem dot_height (x y : ι → ℚ) {N U V : ℕ} (hk : Fintype.card ι ≤ N)
    (hx : ∀ i, height (x i) ≤ U) (hy : ∀ i, height (y i) ≤ V) :
    height (x ⬝ᵥ y) ≤ 1 + N * (U + V + 1) := by
  have h := partial_sum (fun i => x i * y i) Finset.univ
    (fun i => (height_mul _ _).trans (Nat.add_le_add (hx i) (hy i)))
  rw [Finset.card_univ] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

def Fits (S : State ι) (H : ℕ) :=
  (∀ i j, height (S.1 i j) ≤ H) ∧ ∀ i, height (S.2 i) ≤ H

def rowCap {R : Type} [CommSemiring R] (l : R) := 1 + l * (l + l + 1)
def normCap {R : Type} [CommSemiring R] (l : R) := 1 + l * (rowCap l + rowCap l + 1)
def rateCap {R : Type} [CommSemiring R] (l : R) := 2 * l + 23

theorem row_height {S : State ι} {d : ι → ℚ} {l : ℕ}
    (hk : Fintype.card ι ≤ l) (hs : Fits S l) (hd : ∀ i, height (d i) ≤ l) (j : ι) :
    height ((d ᵥ* S.1) j) ≤ rowCap l :=
  dot_height d (fun i => S.1 i j) hk hd (fun i => hs.1 i j)

theorem norm_height {u : ι → ℚ} {l : ℕ} (hk : Fintype.card ι ≤ l)
    (hu : ∀ i, height (u i) ≤ rowCap l) : height (u ⬝ᵥ u) ≤ normCap l :=
  dot_height u u hk hu hu

end FlatnessBits.UpdateSize
