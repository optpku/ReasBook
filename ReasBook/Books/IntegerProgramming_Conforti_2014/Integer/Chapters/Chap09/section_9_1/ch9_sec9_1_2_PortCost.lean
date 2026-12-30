/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortBoot

namespace FlatnessBits.PortCost
open Polynomial LayerProgram LayerReceipt SystemReader
variable {k n : ℕ} {p q : Polynomial ℕ}

noncomputable section

def budget (k : ℕ) (p q : Polynomial ℕ) :=
  X + (5 * X + 6 + q.comp (3 * X) +
    C (LayerLimit.allowance k + 1) *
      (40 * X + C (5 * k) + 40 + p.comp (9 * X + C (2 * k) + 5)))

theorem evaluated (k n : ℕ) (p q : Polynomial ℕ) :
    (budget k p q).eval n = n + PortBoot.limit k p q n := by
  simp only [budget, PortBoot.limit, PortBound.cap, eval_add, eval_C, eval_comp, eval_ofNat,
    eval_mul, eval_X]

theorem transfer (s : Input) {bs : Bits} {r : Receipt s.n}
    (hp : ∀ l, p.eval l = (LayerPort.machine s.n).fuel l)
    (hq : ∀ l, q.eval l = (LayerProbe.machine s.n).fuel l)
    (hc : Correct s.A s.b bs r) (hn : r.time s bs + bs.length ≤ n) :
    ∃ t, solve s.n s.encode ⟨s, rfl, le_rfl⟩ = some (bs, t) ∧
      t + bs.length ≤ (budget s.n p q).eval n := by
  obtain ⟨hi, hr⟩ := hc
  change DirectInitial.initial s.A s.b s.encode rfl = some (r.first, r.descent) at hi
  unfold Receipt.time at hn
  obtain ⟨u, hu, hb⟩ := PortBoot.bounded (n := n) hp hq (known s s.encode rfl hi) hr (by omega)
  have hs : start s s.encode rfl = some (bs, r.descent + u) := by
    rw [start]
    split <;> rename_i e <;> rw [hi] at e <;> cases e
    rw [hu]
    rfl
  rw [entered, hs, Option.map_some, evaluated]
  exact ⟨_, rfl, by omega⟩

/-- Measured calls in the executable framed traversal, including transfers.
No cost is attributed here to the uncompiled host operations. -/
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    let s : Input := ⟨m, k, A, b⟩
    ∃ z t r, solve k (system A b) ⟨s, rfl, le_rfl⟩ = some (TapeReplay.encode z, t) ∧
      TapeEnd.valid A b z ∧ Correct A b (TapeReplay.encode z) r ∧
      t + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := (LayerPort.machine k).polynomial
  obtain ⟨q, hq⟩ := (LayerProbe.machine k).polynomial
  obtain ⟨g, hg⟩ := LayerReceipt.bound k
  refine ⟨(budget k p q).comp g, ?_⟩
  intro m A b s
  obtain ⟨z, _, r, _, hv, hc, _⟩ := LayerReceipt.certified A b
  obtain ⟨t, ht, hb⟩ := transfer s (r := r) hp hq hc (hg A b _ _ hc).2
  exact ⟨z, t, r, ht, hv, hc, by rw [eval_comp]; exact hb⟩

end

end FlatnessBits.PortCost
