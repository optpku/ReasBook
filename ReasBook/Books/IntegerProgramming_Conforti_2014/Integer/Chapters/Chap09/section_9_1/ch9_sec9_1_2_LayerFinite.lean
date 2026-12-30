/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerLimit

namespace FlatnessBits.LayerFinite
open SystemReader LiftPath BranchTape LayerLimit
open FrameGate (Valid rank)
open ReturnControl (seed seed_good)
open ResidualStorage (encode)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem seed_rank (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {y : Sum Bits Bits} {t : ℕ} (he : seed a.toList = some (y, t)) :
    rank (FrameGate.tag y).1 (FrameGate.valid (seed_good s a ha he)) < allowance s.n + 2 := by
  cases y with
  | inl bs => exact Nat.zero_lt_succ _
  | inr ys =>
    obtain ⟨_, hr, _⟩ := WireStart.covers s.A s.b a ha
    obtain ⟨rfl, hl⟩ : ys = encode a.toList ∧ live a.toList := LayerStartTrace.scan _ hr he
    change LiveGuard.measure (MarkerQueue.packet a.toList hl) + 1 < _
    rw [LiveGuard.measured]
    have hu : FrontierWeight.total a.toList ≤ FrontierWeight.weight s.n := by
      cases a with
      | none => exact Nat.zero_le _
      | some r => exact FrontierWeight.initial r
    have hm := limit s.n
    omega

def resume (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : seed a.toList with
  | none => none
  | some (y, t) =>
    let w := FrameGate.tag y
    (LayerLimit.loop s.n (allowance s.n + 2) w.1 (FrameGate.valid (seed_good s a ha he))).map
      fun (z : Bits × ℕ) ↦ (z.1, t + w.2 + z.2)

theorem restored (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) :
    resume s a ha = TransferLoop.resume s a ha := by
  rw [resume, TransferLoop.resume]
  split
  · rename_i e; split <;> rename_i g <;> rw [e] at g <;> cases g
  · rename_i y t e
    dsimp only
    rw [enough _ _ _ (seed_rank s a ha e)]
    split <;> rename_i eq <;> rw [e] at eq <;> cases eq
    rfl

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a, t) => (resume s a (WireStart.legal s xs h he)).map fun v ↦ (v.1, t + v.2)

theorem started (s : Input) (xs : Bits) (h : xs = s.encode) :
    start s xs h = TransferLoop.start s xs h := by
  rw [start, TransferLoop.start]
  split
  · rename_i e; split <;> rename_i g <;> rw [e] at g <;> cases g
  · rename_i e
    rw [restored]
    split <;> rename_i eq <;> rw [e] at eq <;> cases eq
    rfl

def solve (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s, rfl, hs⟩ := h
    simp only [z, DirectHeader.decoded s k hs])).map (fun a ↦ (a.1, z.2 + a.2))

theorem same (xs : Bits) (h : MarkerHeader.Encoded k xs) :
    solve k xs h = LayerSearch.solve k xs h := by
  simp only [solve, LayerSearch.solve, TransferLoop.solve, started]

theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ z t, solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, t) ∧
      TapeEnd.valid A b z ∧ t + (TapeReplay.encode z).length ≤
        f.eval (rational_linear_system_encoding_size A b) ∧
      ∃! r, LayerReceipt.Correct A b (TapeReplay.encode z) r ∧
        t = r.time ⟨m, k, A, b⟩ (TapeReplay.encode z) := by
  obtain ⟨f, hf⟩ := LayerSearch.certified k
  refine ⟨f, ?_⟩
  intro m A b
  obtain ⟨z, t, _, ht, _, hz, _, _, hu⟩ := hf A b
  exact ⟨z, t, (same _ _).trans ht, hz, hu, (LayerReceipt.exact_time A b _ _).mp ht⟩

end FlatnessBits.LayerFinite
