/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelWalk

namespace FlatnessBits.LevelWidth
open Binary LevelWalk RowLoop
attribute [local irreducible] body

def width (k l : ℕ) := (k+2)*(l+8*k)

theorem field_size (a : ℤ) : (field a).length = 4*EncodingSize.integer a + 1 := by
  rw [field,SystemFrames.frame_length,integer,List.length_cons,natural_length,
    EncodingSize.integer_eq]
  omega

theorem increments (a : ℤ) (j : ℕ) :
    (field (a+j)).length ≤ (field a).length + 8*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc,field_size,field_size a]
    rw [field_size,field_size a] at ih
    have h := RestoreSize.integer_add (a+j) 1
    rw [show EncodingSize.integer 1 = 2 by rfl] at h
    omega

theorem capacity (a b : ℤ) (k j : ℕ) (hj : j ≤ k) :
    (state (a+j) b (data a j)).length ≤ width k (state a b []).length := by
  let v := (state a b []).length + 8*k
  have he : (state a b []).length = (field a).length + (field b).length := by
    simp [state]
  have hl (i : ℕ) (hi : i ≤ k) : (field (a+i)).length ≤ v := by
    unfold v
    have := increments a i
    omega
  have hd : (data a j).length ≤ j*v := by
    induction j with
    | zero => simp [data]
    | succ j ih =>
      rw [LevelWalk.next,List.length_append,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (hl _ (by omega))
  change (field (a+j) ++ (field b ++ data a j)).length ≤ (k+2)*v
  rw [List.length_append,List.length_append,add_mul]
  have hb : (field b).length ≤ v := by unfold v; omega
  have ha := hl j hj
  have := hd.trans (Nat.mul_le_mul_right v hj)
  omega

theorem path (a b : ℤ) (k j : ℕ) (hj : j ≤ k) (hc : j ≤ (b-a+1).toNat) :
    Path body (width k (state a b []).length) j (state a b [])
      (state (a+j) b (data a j)) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,add_zero,show data a 0 = [] from rfl]
    exact RowLoop.zero _ _ _
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc,LevelWalk.next]
    exact RowLoop.join (ih (by omega) (by omega))
      (one (LevelWalk.step _ _ _ (by omega)) (capacity a b k j (by omega)))

end FlatnessBits.LevelWidth
