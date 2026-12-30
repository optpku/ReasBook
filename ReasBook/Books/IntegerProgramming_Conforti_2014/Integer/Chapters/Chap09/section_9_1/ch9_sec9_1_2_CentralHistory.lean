/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralDecay

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]
variable (ask : (ι → ℚ) → (ι → ℚ))

/-- The query history is determined by the rational map alone. -/
def history : ℕ → State ι → List (ι → ℚ)
  | 0, _ => []
  | j + 1, S => S.2 :: history j (advance S (ask S.2))

theorem length (j : ℕ) (S : State ι) : (history ask j S).length = j := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih => simp [history,ih]

variable (P : (ι → ℚ) → Prop) (w : ι → ℝ) (ρ : ℝ)
def Separates := ∀ z, ¬ P z → ask z ≠ 0 ∧
  ∀ x, (∀ i, |x i - w i| ≤ ρ) → col (ask z) ⬝ᵥ (x - col z) ≤ 0

theorem remaining (h : Separates ask P w ρ) (j : ℕ) (S : State ι)
    (hb : Box S w ρ) (hp : 0 < volume S)
    (hn : ∀ z ∈ history ask j S, ¬ P z) :
    ∃ T : State ι, Box T w ρ ∧ 0 < volume T ∧
      volume T ≤ volume S * (1 - (rate (Fintype.card ι) : ℝ) / 8) ^ j := by
  induction j generalizing S with
  | zero => exact ⟨S,hb,hp,by simp⟩
  | succ j ih =>
    rw [history] at hn
    obtain ⟨hd,hc⟩ := h S.2 (hn _ List.mem_cons_self)
    obtain ⟨hv,hu⟩ := advance_volume S _ hp hd
    have ha : Box (advance S (ask S.2)) w ρ :=
      fun x hx => advance_keeps S _ hp hd x (hb x hx) (hc x hx)
    obtain ⟨T,ht,ht',he⟩ := ih _ ha hv (fun z hz => hn z (List.mem_cons_of_mem _ hz))
    refine ⟨T,ht,ht',he.trans ?_⟩
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (pow_nonneg
      (by linarith [(rate_bounds (Fintype.card ι)).2.1]) j)

end FlatnessBits.Central
