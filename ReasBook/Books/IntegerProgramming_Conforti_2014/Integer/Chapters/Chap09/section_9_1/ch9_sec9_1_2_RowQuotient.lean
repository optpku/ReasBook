/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowDigit

namespace FlatnessBits.RowQuotient
open Binary BitRoutine FieldBranch RowDigit RowLoop DivisionDigit

def tape (xs : Bits) (d q r : ℕ) := frame xs ++ packet d q r
def body := branch (tag false FieldOps.drop)
  (branch (tag true (update false).tail) (tag true (update true).tail))

theorem digit (xs : Bits) (p : Bool) (d q r : ℕ) (hr : r < d) :
    body.Emits (tape (p::xs) d q r) (true ::
      tape xs d (bring q (decide (d ≤ bring r p))) (bring r p % d)) := by
  refine selected _ _ true (selected _ _ p ?_)
  cases p <;> exact tagged true (second _ (update_ok _ _ _ _ hr))

theorem finish (d q r : ℕ) : body.Emits (tape [] d q r) (false :: pair q r) :=
  selected _ _ false (tagged false (FieldOps.dropped _ _))

theorem size (xs : Bits) (d q r : ℕ) :
    (tape xs d q r).length = 2*xs.length + 4*d.size + 4*q.size + 2*r.size + 13 := by
  simp only [tape,packet,pair,List.length_append,SystemFrames.frame_length,
    integer,List.length_cons,natural_length,Int.natAbs_natCast]
  omega

theorem one_bit (xs : Bits) (p : Bool) (a d : ℕ) (hd : d ≠ 0) :
    body.Emits (tape (p::xs) d (a/d) (a%d)) (true ::
      tape xs d (Nat.bit p a / d) (Nat.bit p a % d)) := by
  have hb : low (Nat.bit p a) = p ∧ Nat.bit p a / 2 = a := by
    cases p <;> simp [low,Nat.bit] <;> omega
  have he := WordDivision.split_num (Nat.bit p a) d hd
  simp only [hb.1,hb.2] at he
  rw [he.1,he.2]
  simpa only [bring,decide_eq_true_eq] using digit xs p d (a/d) (a%d)
    (Nat.mod_lt a (Nat.pos_of_ne_zero hd))

theorem path (a d : ℕ) (hd : d ≠ 0) (xs : Bits) (w : ℕ)
    (hw : 6*(a.size + xs.length) + 6*d.size + 13 ≤ w) :
    Path body w a.size (tape (a.bits.reverse ++ xs) d 0 0)
      (tape xs d (a/d) (a%d)) := by
  induction a using Nat.binaryRec' generalizing xs with
  | zero =>
    simp only [Nat.size_zero,Nat.zero_div,Nat.zero_mod,show Nat.bits 0 = [] by rfl,
      List.reverse_nil,List.nil_append]
    exact RowLoop.zero _ _ _
  | bit p a h ih =>
    have hs : (Nat.bit p a).size = a.size + 1 := by
      rw [← Nat.size_eq_bits_len,Nat.bits_append_bit a p h,List.length_cons,Nat.size_eq_bits_len]
    rw [hs] at hw
    rw [hs,Nat.bits_append_bit a p h,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine RowLoop.join (ih (p::xs) (by rw [List.length_cons]; omega))
      (one (one_bit xs p a d hd) ?_)
    rw [size,List.length_cons]
    have hq := Nat.size_le_size (Nat.div_le_self a d)
    have hr := Nat.size_le_size (Nat.mod_lt a (Nat.pos_of_ne_zero hd)).le
    omega

attribute [local irreducible] body
theorem computed (a d : ℕ) (hd : d ≠ 0) :
    (machine body).Emits (tape a.bits.reverse d 0 0) (pair (a/d) (a%d)) := by
  let w := width (tape a.bits.reverse d 0 0).length
  have hw : w = 4*(2*a.size + 4*d.size + 13)+8 := by
    simp only [w,width,size,List.length_reverse,Nat.size_eq_bits_len,Nat.size_zero,mul_zero,
      add_zero]
  have hp := path a d hd [] w (by rw [List.length_nil,hw]; omega)
  rw [List.append_nil] at hp
  apply commit hp _ _ (finish _ _ _)
  · rw [size,List.length_reverse,Nat.size_eq_bits_len]
    omega
  · change _ ≤ w
    rw [size,List.length_nil,hw]
    have hq := Nat.size_le_size (Nat.div_le_self a d)
    have hr := Nat.size_le_size (Nat.mod_lt a (Nat.pos_of_ne_zero hd)).le
    omega

end FlatnessBits.RowQuotient
