/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerFinite

namespace FlatnessBits.LayerCells
open Binary BranchTape LiftPath ProgramChain
open ResidualStorage (record encode)
variable {k : ℕ}

def pack (rs : Queue k) := rs.flatMap (fun r ↦ frame (record r))

theorem cons (r : Residual k) (rs : Queue k) :
    pack (r :: rs) = frame (record r) ++ pack rs := rfl

theorem length (rs : Queue k) :
    (pack rs).length = 2 * (encode rs).length + rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [cons, List.length_append, SystemFrames.frame_length, ih,
      show encode (r :: rs) = record r ++ encode rs from rfl, List.length_append,
      List.length_cons]
    omega

theorem bound (rs : Queue k) : (pack rs).length ≤ 3 * (encode rs).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have hp : 0 < (record r).length := List.length_pos_iff.mpr (by
      simpa using ResidualStorage.nonempty r [])
    rw [cons, List.length_append, SystemFrames.frame_length,
      show encode (r :: rs) = record r ++ encode rs from rfl, List.length_append]
    omega

/-- Remove exactly the outer frames. Empty fields are skipped.
All tags inside a residual remain untouched. -/
def code : Program :=
  [.pop false 4 0 1, .pop false 4 2 3, .emit false 0, .emit true 0, .halt]

theorem field (x y acc : Bits) :
    Steps code ⟨0, frame x ++ y, [], acc⟩ ⟨0, y, [], x.reverse ++ acc⟩
      (3 * x.length + 1) := by
  induction x generalizing acc with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    have hs : Steps code ⟨0, true :: b :: (frame xs ++ y), [], acc⟩
        ⟨0, frame xs ++ y, [], b :: acc⟩ 3 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [List.length_cons, show 3 * (xs.length + 1) + 1 = 3 + (3 * xs.length + 1) by omega]
    simpa only [frame, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] using join hs (ih (b :: acc))

def cost (rs : Queue k) := 3 * (encode rs).length + rs.length + 2

theorem flatten (rs : Queue k) (acc : Bits) :
    execute code (cost rs) ⟨0, pack rs, [], acc⟩ =
      some (acc.reverse ++ encode rs, cost rs) := by
  induction rs generalizing acc with
  | nil => simp only [show encode ([] : Queue k) = [] from rfl, List.append_nil]; rfl
  | cons r rs ih =>
    have h := field (record r) (pack rs) acc (ih _)
    rw [List.reverse_append, List.reverse_reverse, List.append_assoc] at h
    have he : cost (r :: rs) = cost rs + (3 * (record r).length + 1) := by
      rw [cost, cost, show encode (r :: rs) = record r ++ encode rs from rfl,
        List.length_append, List.length_cons]
      omega
    rw [he]
    exact h

def unpack : BitRoutine := ⟨code, fun n ↦ 2 * n + 2, 2 * Polynomial.X + 2, by simp⟩

theorem unframed (rs : Queue k) :
    run unpack.code (pack rs) (unpack.fuel (pack rs).length) = some (encode rs, cost rs) := by
  refine run_mono (flatten rs []) ?_
  rw [length]
  dsimp only [cost, unpack]
  omega

end FlatnessBits.LayerCells
