/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelRecord

namespace FlatnessBits.LevelSerial

open Binary Polynomial
open PortBatch (Pair pack)
open DescentWriter (put)
open LevelRecord (job cost)

/-- Each iteration writes one child, then joins it to the remaining tape.
Both traversal and accumulated copying are charged. -/
def per (s : ℕ) := 30*s+40+2*(s*(4*s+3))

theorem looped (p : Bits) (ps : List Pair) (s k : ℕ)
    (hs : p.length + (pack ps).length ≤ s) (hk : ps.length < k) :
    ∃ t, LevelRecord.loop p k (pack ps) = some (put p ps,t) ∧
      (put p ps).length ≤ ps.length * (4*s+3) ∧
      (put p ps).length < t ∧ t ≤ ps.length * per s + 5 := by
  induction ps generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨5,LevelRecord.stop _ _,by simp [put],by simp [put],by simp⟩
  | cons z ps ih =>
    obtain ⟨a,b⟩ := z
    cases k with
    | zero => omega
    | succ k =>
      rw [pack,List.length_append,List.length_append,
        SystemFrames.frame_length,SystemFrames.frame_length] at hs
      obtain ⟨t,ht,bl,lt,bt⟩ := ih k (by omega) (Nat.lt_of_succ_lt_succ hk)
      have hlen : ps.length ≤ (pack ps).length := by
        clear ht bl lt bt ih hs hk
        induction ps with
        | nil => simp
        | cons u us hi =>
          rw [pack,List.length_append,List.length_append,SystemFrames.frame_length,
            SystemFrames.frame_length,List.length_cons]
          omega
      have hy := bl.trans (Nat.mul_le_mul_right (4*s+3) (show ps.length ≤ s by omega))
      have he : put p ((a,b)::ps) = job p a b ++ put p ps := rfl
      rw [he,pack,List.length_append,LevelRecord.length,List.length_cons,
        Nat.succ_mul ps.length,Nat.succ_mul ps.length]
      refine ⟨_,LevelRecord.next p a b ht,by omega,?_,?_⟩
      · rw [cost,LevelRecord.length]
        omega
      · have hc : cost p a b (put p ps) ≤ per s := by
          rw [cost,LevelRecord.length,per]
          omega
        omega

def run (xs : Bits) := do
  let (p,ys,t) ← LayerWireRead.splitInput xs
  let (z,u) ← LevelRecord.loop p (ys.length+1) ys
  return (z,t+u)

noncomputable def budget : Polynomial ℕ := 3*X+7+X*(30*X+40+2*(X*(4*X+3)))

theorem written (p : Bits) (ps : List Pair) :
    let xs := frame p ++ pack ps
    ∃ t, run xs = some (put p ps,t) ∧ (put p ps).length < t ∧ t ≤ budget.eval xs.length := by
  intro xs
  have hl : ps.length ≤ (pack ps).length := by
    induction ps with
    | nil => simp
    | cons u us hi =>
      rw [pack,List.length_append,List.length_append,SystemFrames.frame_length,
        SystemFrames.frame_length,List.length_cons]
      omega
  have hs : p.length + (pack ps).length ≤ xs.length := by
    simp only [xs,List.length_append,SystemFrames.frame_length]
    omega
  obtain ⟨t,ht,_,lt,bt⟩ := looped p ps _ _ hs (Nat.lt_succ_of_le hl)
  refine ⟨3*p.length+2+t,?_,lt.trans_le (Nat.le_add_left _ _),?_⟩
  · simp only [xs,run,LayerWireRead.split_ok,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · have h := bt.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (per xs.length)
      (show ps.length ≤ xs.length by omega)) 5)
    simp only [budget,eval_add,eval_mul,eval_ofNat,eval_X]
    unfold per at h
    omega

end FlatnessBits.LevelSerial
