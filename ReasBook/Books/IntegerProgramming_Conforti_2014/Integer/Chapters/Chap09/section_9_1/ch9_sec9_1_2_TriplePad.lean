/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LoadedShear
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapField

namespace FlatnessBits.TriplePad
open Stream SwapField
def zeros (n : ℕ) := List.replicate n false
def digits : Block := fun k ↦
  [.pop false (k+3) (k+3) (k+1),.pop false (k+3) (k+2) (k+2),.emit false k]
def sign : Block := fun k ↦ [.pop false (k+2) (k+1) (k+1),.emit false (k+2)]
def single : Block := fun k ↦ [.emit false (k+1)]
def skip := sign ⊙ₛ digits

theorem read_digits (n : ℕ) :
    Pass digits (natural n) [] [] (zeros n.size) (3*n.size+1) := by
  induction n using Nat.binaryRec' with
  | zero =>
    intro pre post tail acc out fuel cost p h
    simp [zeros,natural,p,SwapField.state,digits,List.append_assoc,execute,advance] at h ⊢
    rw [h]; rfl
  | bit b n hb ih =>
    rw [show natural (Nat.bit b n) = true :: b :: natural n by
      simp [natural, Nat.bits_append_bit n b hb]]
    have hs : (Nat.bit b n).size = n.size + 1 := by
      apply Nat.size_bit
      intro he
      have h := Nat.bits_append_bit n b hb
      simp [he] at h
    rw [hs,show zeros (n.size+1) = [false] ++ zeros n.size by
      simp [zeros,List.replicate_succ]]
    intro pre post tail acc out fuel cost p h
    have e := ih pre post tail (acc ++ [false]) out fuel cost (by simpa [p] using h)
    have ar (k : ℕ) : k+(3*(n.size+1)+1) = k+(3*n.size+1)+3 := by omega
    rw [ar,ar]
    cases b <;> simp [p,SwapField.state,digits,List.append_assoc,execute,advance] at e ⊢
    all_goals rw [e]; rfl

theorem read_sign (b : Bool) : Pass sign [b] [] [] [false] 2 := by
  intro pre post tail acc out fuel cost p h
  cases b <;> simp [p,SwapField.state,sign,List.append_assoc,execute,advance] at h ⊢ <;> rw [h] <;> rfl

theorem unit_zero : Pass single [] [] [] [false] 1 := by
  intro pre post tail acc out fuel cost p h
  simp [p,SwapField.state,single,List.append_assoc,execute,advance] at h ⊢
  rw [h]; rfl

theorem skipped (z : ℤ) :
    Pass skip (integer z) [] [] (zeros (z.natAbs.size+1)) (2+(3*z.natAbs.size+1)) := by
  simpa [integer,skip,zeros,List.replicate_succ] using
    (read_sign (decide (z < 0))).seq (read_digits z.natAbs)

def block := echo ⊙ₛ (single ⊙ₛ (skip ⊙ₛ skip))
def cost (x y a : ℤ) := 1+(2*(integer x).length+
  (1+((2+(3*y.natAbs.size+1))+(2+(3*a.natAbs.size+1)))))

theorem prepared (x y a : ℤ) (tail : Bits) :
    run (program block) ((integer x ++ (integer y ++ integer a)) ++ tail) (cost x y a) =
      some (WordReader.input (WordShear.width x y a) x,cost x y a) := by
  have h := complete ((echoed x []).seq (unit_zero.seq ((skipped y).seq (skipped a)))) tail
  have hw : WordShear.width x y a - x.natAbs.size =
      1+((y.natAbs.size+1)+(a.natAbs.size+1)) := by
    simp only [WordShear.width,EncodingSize.integer_eq]; omega
  rw [WordReader.input,hw]
  simpa only [block,cost,zeros,List.nil_append,List.replicate_add,List.replicate_one] using h

end FlatnessBits.TriplePad
