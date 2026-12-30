/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateRaw

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)

variable {ι : Type}

theorem enlarge {S : State ι} {l t : ℕ} (hs : Fits S l) (h : l ≤ t) : Fits S t :=
  ⟨fun i j => (hs.1 i j).trans h, fun i => (hs.2 i).trans h⟩

variable [Fintype ι] [DecidableEq ι]

theorem init_fits (b q : ℕ) : Fits (initial ι q) (width (Fintype.card ι) b q) := by
  have hp : height ((2 : ℚ) ^ q) ≤ q + 2 := by
    simpa [Nat.size_pow,Nat.add_assoc] using cast_height (2 ^ q)
  have hz : height 0 ≤ width (Fintype.card ι) b q := by
    rw [show height 0 = 1 by decide,width]
    omega
  refine ⟨?_,fun _ => hz⟩
  intro i j
  by_cases he : i = j
  · simp only [initial,Matrix.smul_apply,Matrix.one_apply,if_pos he,smul_eq_mul,mul_one]
    exact hp.trans (by unfold width; omega)
  · simpa only [initial,Matrix.smul_apply,Matrix.one_apply,if_neg he,smul_eq_mul,mul_zero] using hz

/-- Retain the state that enters each call, in the same order as the queries. -/
def states (b : ℕ) (ask : (ι → ℚ) → (ι → ℚ)) : ℕ → State ι → List (State ι)
  | 0, _ => []
  | j + 1, S => S :: states b ask j (step b S (ask S.2))

theorem centers (b : ℕ) (ask : (ι → ℚ) → (ι → ℚ)) (j : ℕ) (S : State ι) :
    (states b ask j S).map Prod.snd = path b ask j S := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih => simp only [states,List.map_cons,path,ih]

theorem history_bound (b : ℕ) (ask : (ι → ℚ) → (ι → ℚ)) (j q : ℕ) (S : State ι)
    (hs : bounded S (2 ^ q)) (hf : Fits S (width (Fintype.card ι) b q)) :
    ∀ T ∈ states b ask j S, Fits T
      (width (Fintype.card ι) b (q + j * (Fintype.card ι + 4))) := by
  induction j generalizing S q with
  | zero => simp [states]
  | succ j ih =>
    intro T ht
    rw [states,List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact enlarge hf (by unfold width; omega)
    · let d := ask S.2
      obtain ⟨ha,hc⟩ := width_step b q S d hs
      have hf' : Fits (step b S d) (width (Fintype.card ι) b (q + (Fintype.card ι + 4))) :=
        ⟨fun i r => (to_height _).trans (ha i r),fun i => (to_height _).trans (hc i)⟩
      rw [Nat.succ_mul,← add_assoc,add_right_comm]
      exact ih _ _ (step_bound b S d hs) hf' T ht

end FlatnessBits.UpdateSize
