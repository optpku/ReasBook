/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateLoop

namespace FlatnessBits.UpdateRoot
open Binary BitRoutine GraphJoin FieldBranch FieldOps RowArithmetic
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)

attribute [local irreducible] body

theorem path (n a w k : ℕ) (hl : a ≤ n.sqrt) (hu : n.sqrt < a + 2 ^ w) (hw : w ≤ k) :
    RowLoop.Path body (RowLoop.width (state n 0 k).length) w
      (state n a w) (state n n.sqrt 0) := by
  induction w generalizing a with
  | zero =>
    rw [pow_zero] at hu
    have he : a = n.sqrt := by omega
    subst a
    exact RowLoop.zero _ _ _
  | succ w ih =>
    obtain ⟨h₁,h₂⟩ := shrink hl hu
    have he := RowLoop.join (RowLoop.one (more n a w) (fits hl hw))
      (ih _ h₁ h₂ (by omega))
    rw [add_comm 1 w] at he
    exact he

def init := RowDigit.combine (constInt 0) (RowDigit.combine copyBits (BinaryClock.compile [0,1]))
def machine := init.seq (RowLoop.machine body)

theorem setup (n : ℕ) : init.Emits (integer n) (state n 0 (integer n).length) := by
  have h := BinaryClock.generates [0,1] (integer n)
  simp only [ClockDigits.value,mul_zero,zero_add,mul_one,add_zero] at h
  exact concat (chain (constant 0 _) (framed _)) (concat (chain (copy_spec _) (framed _)) h)

/-- The precision counter is generated from the input itself. -/
theorem sqrt_ok (n : ℕ) : machine.Emits (integer n) (integer n.sqrt) := by
  let k := (integer n).length
  have hk : n.size ≤ k := by unfold k; rw [int_length]; omega
  have hn : n.sqrt < 0 + 2 ^ k := by
    rw [zero_add]
    exact ((Nat.sqrt_le_self _).trans_lt (Nat.lt_size_self _)).trans_le
      (Nat.pow_le_pow_right (by decide) hk)
  have hp := path n 0 k k (Nat.zero_le _) hn le_rfl
  apply chain (setup n)
  exact RowLoop.commit hp (by rw [state_length]; omega)
    (fits le_rfl (Nat.zero_le _)) (done _ _)

end FlatnessBits.UpdateRoot
