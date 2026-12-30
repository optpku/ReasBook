/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateShape

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rawCap {R : Type} [CommSemiring R] (x : R) :=
  (1 + x * (x + shapeCap x + 1)) + moveCap x

theorem raw_height (S : State ι) (d : ι → ℚ) {l : ℕ} (hk : Fintype.card ι ≤ l)
    (hs : Fits S l) (hd : ∀ i, height (d i) ≤ l) :
    Fits (Central.advance S d) (rawCap l) := by
  let u := d ᵥ* S.1
  have hu : ∀ j, height (u j) ≤ rowCap l := row_height hk hs hd
  constructor
  · intro i j
    have h := dot_height (S.1 i) (fun r => update u r j) hk (hs.1 i)
      (fun r => shape_height u hk hu r j)
    exact h.trans (Nat.le_add_right _ _)
  · exact fun i => (move_height S u hk hs hu i).trans (Nat.le_add_left _ _)

open BallSpace Polynomial
variable {n : ℕ}

/-- Sum of textbook rational lengths, before any dyadic truncation. -/
def tableSize (T : State (Index n)) := ((entries T).map EncodingSize.rational).sum

theorem table_bound (T : State (Index n)) {h : ℕ} (ht : Fits T h) :
    tableSize T ≤ dim n * (dim n + 1) * (2 * h + 1) := by
  have he (q) (hq : q ∈ entries T) : height q ≤ h := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hq
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ht.2 i
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact ht.1 i j
  have hb := List.sum_le_card_nsmul ((entries T).map EncodingSize.rational) (2 * h + 1)
    (by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact (to_length q).trans (by have := he q hq; omega))
  simpa only [tableSize,List.length_map,entries_length,smul_eq_mul] using hb

noncomputable def rawPoly : Polynomial ℕ := X * (X + 1) * (2 * rawCap X + 1)

theorem eval_raw (l : ℕ) :
    rawPoly.eval l = l * (l + 1) * (2 * rawCap l + 1) := by
  simp only [rawPoly,rawCap,shapeCap,moveCap,normCap,rowCap,rateCap,
    eval_mul,eval_add,eval_one,eval_X,eval_ofNat]

theorem raw_size (S : State (Index n)) (d : Space n ℚ) {l : ℕ} (hk : dim n ≤ l)
    (hs : Fits S l) (hd : ∀ i, height (d i) ≤ l) :
    tableSize (Central.advance S d) ≤ rawPoly.eval l := by
  apply (table_bound _ (raw_height S d (by rw [dimension]; exact hk) hs hd)).trans
  rw [eval_raw]
  gcongr

end FlatnessBits.UpdateSize
