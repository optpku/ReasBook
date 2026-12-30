/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowLoop

namespace FlatnessBits.RowDigit
open Binary BitRoutine GraphJoin FieldBranch FieldOps RowArithmetic DivisionDigit
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)
variable {x : Bits} {a b : BitRoutine} {u v : ℤ}

def add (a b : BitRoutine) :=
  (together (constInt 0) (together b a)).seq RawAdd.add

theorem sum (ha : a.Emits x (integer u)) (hb : b.Emits x (integer v)) :
    (add a b).Emits x (integer (u+v)) :=
  chain (concat (constant _ _) (concat hb ha)) (RawAdd.add_spec u v)

def twice (p : Bool) (a : BitRoutine) :=
  add (add a a) (constInt (if p then 1 else 0))

theorem doubled (p : Bool) {n : ℕ} (h : a.Emits x (integer n)) :
    (twice p a).Emits x (integer (bring n p)) := by
  have e : (bring n p : ℤ) = (n : ℤ) + n + (if p then 1 else 0) := by
    cases p <;> simp [bring] <;> omega
  rw [e]
  exact sum (sum h h) (constant _ _)

def pair (n d : ℕ) := frame (integer n) ++ integer d
def packet (d q r : ℕ) := frame (integer d) ++ pair q r
def combine (a b : BitRoutine) := together (a.seq (wrap false)) b

theorem paired {n d : ℕ} (ha : a.Emits x (integer n)) (hb : b.Emits x (integer d)) :
    (combine a b).Emits x (pair n d) := concat (chain ha (framed _)) hb

def trial (p : Bool) := twice p (drop.seq drop)
def diff (p : Bool) := sub (trial p) peek
def write (p take : Bool) :=
  combine (twice take (drop.seq peek)) (if take then diff p else trial p)
def update (p : Bool) :=
  combine peek ((together ((diff p).seq ChildRestore.flag) copyBits).seq
    (branch (write p true) (write p false)))

theorem trial_ok (p : Bool) (d q r : ℕ) :
    (trial p).Emits (packet d q r) (integer (bring r p)) :=
  doubled p (chain (dropped _ _) (dropped _ _))

theorem diff_ok (p : Bool) (d q r : ℕ) :
    (diff p).Emits (packet d q r) (integer ((bring r p : ℤ) - d)) :=
  subtracted (trial_ok p d q r) (peeked _ _)

theorem write_ok (p t : Bool) (d q r : ℕ) (ht : t = decide (d ≤ bring r p)) (hr : r < d) :
    (write p t).Emits (packet d q r) (pair (bring q t) (bring r p % d)) := by
  have hlt : bring r p < d+d := by unfold bring; split <;> omega
  apply paired (doubled t (chain (dropped _ _) (peeked _ _)))
  cases t
  · have h : bring r p < d := by simpa using ht
    rw [Nat.mod_eq_of_lt h]
    exact trial_ok p d q r
  · have h : d ≤ bring r p := by simpa using ht
    have e : ((bring r p % d : ℕ) : ℤ) = (bring r p : ℤ) - d := by
      rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : bring r p - d < d)]
      omega
    rw [e]
    exact diff_ok p d q r

theorem update_ok (p : Bool) (d q r : ℕ) (hr : r < d) :
    (update p).Emits (packet d q r)
      (packet d (bring q (decide (d ≤ bring r p))) (bring r p % d)) := by
  have h := chain (diff_ok p d q r) (RowFilter.sign_bit _)
  refine concat (chain (peeked _ _) (framed _)) (chain (concat h (copy_spec _)) ?_)
  apply selected
  have he : decide ((bring r p : ℤ) - d < 0) = !decide (d ≤ bring r p) := by
    by_cases e : d ≤ bring r p
    · simp [sub_neg,e,not_lt.mpr e]
    · simp [sub_neg,e,lt_of_not_ge e]
  rw [he]
  cases ht : decide (d ≤ bring r p) <;> exact write_ok _ _ _ _ _ ht.symm hr

end FlatnessBits.RowDigit
