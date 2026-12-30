/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedSupport

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]
def step (b : ℕ) (S : State ι) (d : ι → ℚ) :=
  trim (places (Fintype.card ι) b) (Central.advance S d)

theorem progress (b : ℕ) (S : State ι) (d : ι → ℚ) (w : ι → ℝ)
    (hv : 0 < volume S) (hd : d ≠ 0) (hb : Box S w (grid b))
    (hc : ∀ x, (∀ i, |x i - w i| ≤ grid b) → col d ⬝ᵥ (x - col S.2) ≤ 0) :
    Box (step b S d) w (grid b) ∧ 0 < volume (step b S d) ∧
    volume (step b S d) ≤ volume S * (1 - (rate (Fintype.card ι) : ℝ) / 8) := by
  have ha : Box (Central.advance S d) w (grid b) :=
    fun x hx => advance_keeps S _ hv hd x (hb x hx) (hc x hx)
  have he := close (le_refl (places (Fintype.card ι) b)) (Central.advance S d)
  obtain ⟨hp,hu⟩ := volume_error ha (advance_volume S d hv hd).1 he
  exact ⟨fun x hx => keeps S _ d hv hd ha he x (hb x hx) (hc x hx),hp,shrink S _ d hv hd hu⟩

variable (b : ℕ)
variable (ask : (ι → ℚ) → (ι → ℚ))

/-- The query path is determined by the rational map alone. -/
def path : ℕ → State ι → List (ι → ℚ)
  | 0, _ => []
  | j + 1, S => S.2 :: path j (step b S (ask S.2))

theorem path_length (j : ℕ) (S : State ι) : (path b ask j S).length = j := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih => simp [path,ih]

variable (P : (ι → ℚ) → Prop) (w : ι → ℝ)

theorem residual (h : Separates ask P w (grid b)) (j : ℕ) (S : State ι)
    (hb : Box S w (grid b)) (hp : 0 < volume S)
    (hn : ∀ z ∈ path b ask j S, ¬ P z) :
    ∃ T : State ι, Box T w (grid b) ∧ 0 < volume T ∧
      volume T ≤ volume S * (1 - (rate (Fintype.card ι) : ℝ) / 8) ^ j := by
  induction j generalizing S with
  | zero => exact ⟨S,hb,hp,by simp⟩
  | succ j ih =>
    rw [path] at hn
    obtain ⟨hd,hc⟩ := h S.2 (hn _ List.mem_cons_self)
    obtain ⟨ha,hv,hu⟩ := progress b S _ w hp hd hb hc
    obtain ⟨T,ht,ht',he⟩ := ih _ ha hv (fun z hz => hn z (List.mem_cons_of_mem _ hz))
    refine ⟨T,ht,ht',he.trans ?_⟩
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (pow_nonneg
      (by linarith [(rate_bounds (Fintype.card ι)).2.1]) j)

end FlatnessBits.Rounded
