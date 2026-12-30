/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerBoot

namespace FlatnessBits.LayerProgram
open SystemReader LiftPath LayerReceipt
variable {k m : ℕ}

theorem known (s : Input) (xs : Bits) (h : xs = s.encode) {a : Answer s.n} {t : ℕ}
    (he : DirectInitial.initial s.A s.b xs h = some (a,t)) : LayerBoot.Known a := by
  subst xs
  obtain ⟨z,_,r,_,_,⟨hi,hr⟩,_⟩ := LayerReceipt.certified s.A s.b
  change DirectInitial.initial s.A s.b s.encode rfl = some (r.first,r.descent) at hi
  rw [he] at hi
  cases hi
  exact ⟨_, LayerAssemble.start hr⟩

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a,t) => (LayerBoot.run a (known s xs h he)).map fun y ↦ (y.1,t+y.2)

theorem start_ok (s : Input) {bs : Bits} {r : Receipt s.n}
    (hc : Correct s.A s.b bs r) : ∃ t, start s s.encode rfl = some (bs,t) := by
  obtain ⟨hi,hr⟩ := hc
  change DirectInitial.initial s.A s.b s.encode rfl = some (r.first,r.descent) at hi
  obtain ⟨u,hu⟩ := LayerBoot.complete (known s s.encode rfl hi) (LayerAssemble.start hr)
  refine ⟨r.descent+u, ?_⟩
  rw [start]
  split <;> rename_i e <;> rw [hi] at e <;> cases e
  rw [hu]
  rfl

def solve (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s, rfl, hs⟩ := h
    simp only [z, DirectHeader.decoded s k hs])).map (fun a ↦ (a.1, z.2 + a.2))

theorem entered (s : Input) :
    solve s.n s.encode ⟨s,rfl,le_rfl⟩ =
      (start s s.encode rfl).map fun a ↦ (a.1,MarkerHeader.cost s + a.2) := by
  simp only [solve, DirectHeader.decoded s s.n le_rfl]

/-- Equal answer tapes for all systems. The two measured subtotals need
not agree. This does not bill the remaining host computations. -/
theorem certified (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) :
    let s : Input := ⟨m,k,A,b⟩
    ∃ z t u r, solve k (system A b) ⟨s,rfl,le_rfl⟩ = some (TapeReplay.encode z,t) ∧
      LayerSearch.solve k (system A b) ⟨s,rfl,le_rfl⟩ = some (TapeReplay.encode z,u) ∧
      TapeEnd.valid A b z ∧ Correct A b (TapeReplay.encode z) r := by
  intro s
  obtain ⟨z,u,r,he,hv,hc,_⟩ := LayerReceipt.certified A b
  obtain ⟨w,hw⟩ := start_ok s (r := r) hc
  refine ⟨z,MarkerHeader.cost s+w,u,r,?_,he,hv,hc⟩
  change solve s.n s.encode ⟨s,rfl,le_rfl⟩ = _
  rw [entered,hw]
  rfl

end FlatnessBits.LayerProgram
