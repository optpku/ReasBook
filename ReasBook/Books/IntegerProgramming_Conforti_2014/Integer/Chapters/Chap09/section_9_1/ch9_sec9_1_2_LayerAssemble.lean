/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerRequests
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerDepth
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10

namespace FlatnessBits.LayerAssemble
open BranchTape LiftPath LayerCells LayerTask LayerControl LayerReceipt
open ResidualStorage (encode)
variable {k m : ℕ} {a : Answer k} {bs : Bits}

def Start (a : Answer k) (bs : Bits) :=
  (∃ c, LayerReadout.Scan a.toList bs c) ∨
  ∃ c i, LayerOutgoing.Miss k (encode a.toList) c ∧
    i ≤ LayerLimit.allowance k + 1 ∧ Route a.toList i bs

theorem start {xs : List (LayerTrail.Entry k)} {t : LayerTally.Tally k}
    (h : LayerTally.Real a.toList xs bs t) : Start a bs := by
  generalize eq : a.toList = qs at h
  cases h with
  | seedHit _ hs => subst qs; exact .inl ⟨_, hs⟩
  | loop _ hm hp hf hr _ hl =>
    subst qs
    obtain ⟨j, hj, ht⟩ := LayerRequests.terminal hf hl
    exact .inr ⟨_, _, hm, Nat.add_le_add (LayerDepth.initial a hp) hj,
      LayerRequests.prefixRoute hr ht⟩

theorem launched {cell : BitRoutine} (hc : Ready k cell) (h : Start a bs) :
    (launch k (lifted k cell)).Emits (pack a.toList) bs := by
  rcases h with ⟨_, hs⟩ | ⟨_, _, hm, hi, ht⟩
  · exact LayerSwitch.solved _ (LayerProbe.hit hs)
  exact LayerSwitch.queued (LayerProbe.miss (rs := a.toList) hm) (compile ht hc _ hi)

def Initial (k : ℕ) (first : BitRoutine) :=
  ∀ {l : ℕ} (A : Matrix (Fin l) (Fin k) ℚ) (b : Fin l → ℚ) (a : Answer k) (u : ℕ),
    DirectInitial.initial A b (system A b) rfl = some (a,u) →
      first.Emits (system A b) (pack a.toList)

def program (k : ℕ) (first cell : BitRoutine) := first.seq (launch k (lifted k cell))

theorem emitted {first cell : BitRoutine} (hi : Initial k first) (hc : Ready k cell)
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) {r : Receipt k} (h : Correct A b bs r) :
    (program k first cell).Emits (system A b) bs :=
  BitRoutine.chain (hi A b _ _ h.1) (launched hc (start (a := r.first) h.2))

/-- Composition lemma. The two local compilation obligations are explicit. -/
theorem compose {first cell : BitRoutine} (hi : Initial k first) (hc : Ready k cell) :
    LenstraSearch k := by
  obtain ⟨p, hp⟩ := (program k first cell).polynomial
  refine ⟨⟨(program k first cell).code, p⟩, ?_⟩
  intro l A b
  obtain ⟨z, _, r, _, hv, h, _⟩ := certified A b
  have he := BitRoutine.to_solver p hp (emitted hi hc A b h)
  cases z with
  | none => exact .inr ⟨hv, he⟩
  | some z => exact .inl ⟨⟨z, hv⟩, he⟩

end FlatnessBits.LayerAssemble
