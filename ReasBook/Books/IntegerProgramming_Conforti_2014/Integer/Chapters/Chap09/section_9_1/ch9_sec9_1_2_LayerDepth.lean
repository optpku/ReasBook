/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSwitch

namespace FlatnessBits.LayerDepth
open BranchTape LiftPath LayerMove LayerTrail
open ResidualStorage (encode)
open MarkerQueue (packet)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem drop (r : Residual k) (rs zs : Queue k) (hl : live (r :: rs))
    {ys : Bits} {u : ℕ} (hv : serve r rs hl = some (.inr ys, u))
    (he : ys ++ encode rs = encode zs) :
    FrontierWeight.total zs < FrontierWeight.total (r :: rs) := by
  have hn : (packet _ hl).val ≠ [] := ResidualStorage.nonempty r (encode rs)
  have hs := action r rs hl hn
  rw [hv, Option.map_some] at hs
  simp only [VisitTransfer.word, he] at hs
  have hz : live zs := by
    obtain ⟨qs, hq, h⟩ := TransferLoop.legal hs _ rfl
    cases ResidualStorage.injective k hq
    exact h
  have hd := TransferLoop.decrease (FrameGate.queue_ok (packet _ hl)) (FrameGate.busy hn) hs
  change LiveGuard.measure (packet zs hz) + 1 < LiveGuard.measure (packet _ hl) + 1 at hd
  rw [LiveGuard.measured, LiveGuard.measured] at hd
  omega

theorem bound {rs zs : Queue k} {xs : List (Entry k)} (h : Trail rs xs zs) :
    xs.length + FrontierWeight.total zs ≤ FrontierWeight.total rs := by
  induction h with
  | nil => simp
  | cons hl hv he _ ih =>
    have hd := drop _ _ _ hl hv he
    rw [List.length_cons]
    omega

theorem initial (a : Answer k) {zs : Queue k} {xs : List (Entry k)}
    (h : Trail a.toList xs zs) : xs.length ≤ LayerLimit.allowance k := by
  have hu : FrontierWeight.total a.toList ≤ FrontierWeight.weight k := by
    cases a with
    | none => exact Nat.zero_le _
    | some r => exact FrontierWeight.initial r
  have hm := LayerLimit.limit k
  have hd := bound h
  omega

end FlatnessBits.LayerDepth
