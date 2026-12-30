/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowDivide

namespace FlatnessBits.RowEuclid
open Binary BitRoutine FieldOps FieldBranch RowDigit RowLoop GcdRounds GraphJoin
open MatrixCommit (copyBits copy_spec)
attribute [local irreducible] RowDivide.rem

def body := (together (drop.seq VectorNonzero.routine) copyBits).seq
  (branch (tag false peek) (tag true (combine drop RowDivide.rem)))

theorem check (a b : ℕ) :
    (together (drop.seq VectorNonzero.routine) copyBits).Emits (pair a b)
      (decide (b ≠ 0) :: pair a b) := by
  have h := RowFilter.not_zero (b : ℤ)
  simp only [ne_eq,Int.natCast_eq_zero] at h
  exact concat (chain (dropped _ _) h) (copy_spec _)

theorem done (a : ℕ) : body.Emits (pair a 0) (false :: integer a) :=
  chain (check a 0) (selected _ _ false (tagged false (peeked _ _)))

theorem more (a b : ℕ) (hb : b ≠ 0) : body.Emits (pair a b) (true :: pair b (a%b)) := by
  have h := check a b
  rw [decide_eq_true hb] at h
  exact chain h (selected _ _ true (tagged true
    (paired (dropped _ _) (RowDivide.remainder a b hb))))

attribute [local irreducible] body

theorem size (a b : ℕ) : (pair a b).length = 4*a.size + 2*b.size + 7 := by
  simp only [pair,List.length_append,SystemFrames.frame_length,integer,List.length_cons,
    natural_length,Int.natAbs_natCast]
  omega

theorem trace (a b l : ℕ) (ha : a.size ≤ l) (hb : b.size ≤ l) :
    Path body (6*l+7) (rounds a b) (pair a b) (pair (Nat.gcd a b) 0) ∧
    (Nat.gcd a b).size ≤ l := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hz : b = 0
    · subst b
      rw [stop,Nat.gcd_zero_right]
      exact ⟨RowLoop.zero _ _ _,ha⟩
    have hr := Nat.mod_lt a (Nat.pos_of_ne_zero hz)
    obtain ⟨hp,hg⟩ := ih (a%b) hr b hb ((Nat.size_le_size hr.le).trans hb)
    have he : Nat.gcd a b = Nat.gcd b (a%b) := by
      rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm]
    rw [he,step a b hz]
    refine ⟨?_,hg⟩
    exact RowLoop.join (one (more a b hz) (by rw [size]; omega)) hp

def routine := machine body

theorem gcd (a b : ℕ) : routine.Emits (pair a b) (integer (Nat.gcd a b)) := by
  let l := max a.size b.size
  have he : 6*l+7 ≤ width (pair a b).length := by
    rw [width,size]
    unfold l
    omega
  obtain ⟨p,hg⟩ := trace a b l (le_max_left _ _) (le_max_right _ _)
  have monotone {u v : Bits} {w n : ℕ} (hp : Path body w n u v)
      (hw : w ≤ width (pair a b).length) : Path body (width (pair a b).length) n u v := by
    intro z t ht
    obtain ⟨k,hk,hb⟩ := hp ht
    obtain ⟨q,hq⟩ := body.polynomial
    refine ⟨k,hk,hb.trans (Nat.add_le_add ?_ (le_refl _))⟩
    rw [← hq,← hq]
    exact Nat.mul_le_mul_left _ (evalMono q hw)
  refine commit (monotone p he) ((GcdRounds.bound a b).trans ?_) ?_ (done _)
  · rw [size]
    omega
  · rw [size,Nat.size_zero]
    omega

end FlatnessBits.RowEuclid
