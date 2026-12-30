/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TriplePad
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ExactSwap

/-! Fixed programs preparing all operands of a row update from one signed triple.
The second and third projections restore the saved prefix before counting it. -/
namespace FlatnessBits.OperandPad
open Stream SwapField TriplePad
open WordShear (width)

def input (x y a : ℤ) := integer x ++ (integer y ++ integer a)

theorem size (x y a : ℤ) : (input x y a).length = 2 * width x y a := by
  simp only [input,List.length_append,integer,List.length_cons,natural_length,
    width,EncodingSize.integer_eq]
  omega

theorem takeBack {f : Block} {x y u : Bits} {t : ℕ}
    (h : Pass f (x ++ u) [] [] y t) :
    Pass (SwapField.restore ⊙ₛ f) u x.reverse [] y (t + (2*x.length+1)) := by
  intro pre post tail acc out fuel cost p he
  have hs : (SwapField.restore pre.length).length = 3 := rfl
  have e := h (pre ++ SwapField.restore pre.length) post tail acc out fuel cost
    (by simpa [p,seqB,List.length_append,List.append_assoc,Nat.add_assoc] using he)
  have h' := restored pre (f (pre.length + 3) ++ post) x.reverse
    (u ++ tail) acc out (fuel+t) (cost+t)
    (by simpa only [List.reverse_reverse,List.append_assoc,List.length_append,hs] using e)
  simpa only [p,seqB,hs,List.append_assoc,List.length_reverse,Nat.add_assoc] using h'

theorem save_more (z : ℤ) (r : Bits) :
    Pass save (integer z) r ((integer z).reverse ++ r) [] (2*(integer z).length) := by
  simpa [save,integer,List.reverse_cons,Nat.mul_add,Nat.add_comm] using
    (saved_bit (decide (z < 0)) r).seq (saved_nat z.natAbs _)

def two := single ⊙ₛ (skip ⊙ₛ skip)
def second := save ⊙ₛ echo ⊙ₛ SwapField.restore ⊙ₛ two
def third := save ⊙ₛ save ⊙ₛ echo ⊙ₛ SwapField.restore ⊙ₛ two

theorem pad_two (x a : ℤ) :
    Pass two (integer x ++ integer a) [] [] (zeros (x.natAbs.size+a.natAbs.size+3))
      (3*x.natAbs.size+3*a.natAbs.size+7) := by
  have h := unit_zero.seq ((skipped x).seq (skipped a))
  rw [show x.natAbs.size+a.natAbs.size+3 = 1+((x.natAbs.size+1)+(a.natAbs.size+1)) by omega,
      show 3*x.natAbs.size+3*a.natAbs.size+7 =
        1+((2+(3*x.natAbs.size+1))+(2+(3*a.natAbs.size+1))) by omega]
  simpa only [two,zeros,List.replicate_add,List.replicate_one,List.nil_append] using h

def middle (x y a : ℤ) := 1+(2*(integer x).length+
  (2*(integer y).length+(3*x.natAbs.size+3*a.natAbs.size+7+(2*(integer x).length+1))))

theorem second_spec (x y a : ℤ) (tail : Bits) :
    run (program second) (input x y a ++ tail) (middle x y a) =
      some (WordReader.input (width x y a) y,middle x y a) := by
  have h := complete ((saved x).seq ((echoed y _).seq (takeBack (pad_two x a)))) tail
  rw [WordReader.input,show width x y a - y.natAbs.size =
    x.natAbs.size+a.natAbs.size+3 by simp only [width,EncodingSize.integer_eq]; omega]
  simpa only [input,second,middle,zeros,List.nil_append] using h

def last (x y a : ℤ) := 1+(2*(integer x).length+(2*(integer y).length+
  (2*(integer a).length+(3*x.natAbs.size+3*y.natAbs.size+7+
    (2*(integer x ++ integer y).length+1)))))

theorem third_spec (x y a : ℤ) (tail : Bits) :
    run (program third) (input x y a ++ tail) (last x y a) =
      some (WordReader.input (width x y a) a,last x y a) := by
  have hp := pad_two x y
  have ht := takeBack (x := integer x ++ integer y) (u := [])
    (by rw [List.append_nil]; exact hp : Pass two ((integer x ++ integer y) ++ []) [] []
      (zeros (x.natAbs.size+y.natAbs.size+3)) (3*x.natAbs.size+3*y.natAbs.size+7))
  rw [List.reverse_append] at ht
  have h := complete ((saved x).seq ((save_more y _).seq ((echoed a _).seq ht))) tail
  rw [WordReader.input,show width x y a - a.natAbs.size =
    x.natAbs.size+y.natAbs.size+3 by simp only [width,EncodingSize.integer_eq]; omega]
  simpa only [input,third,last,zeros,List.nil_append,List.append_nil] using h

def literal : Block := fun k ↦
  [.emit true (k+1),.emit true (k+2),.emit true (k+3),.emit false (k+4),
    .pop false (k+5) (k+5) (k+5)]
def minus := literal ⊙ₛ digits ⊙ₛ skip ⊙ₛ skip

theorem literal_spec (b : Bool) : Pass literal [b] [] [] (integer (-1)) 5 := by
  intro pre post tail acc out fuel cost p h
  rw [show integer (-1) = [true,true,true,false] from rfl] at h
  cases b <;> simp [p,SwapField.state,literal,List.append_assoc,execute,advance] at h ⊢ <;>
    rw [h] <;> rfl

theorem minus_spec (x y a : ℤ) (tail : Bits) :
    run (program minus) (input x y a ++ tail) (3*width x y a+4) =
      some (WordReader.input (width x y a) (-1),3*width x y a+4) := by
  have h := complete ((literal_spec (decide (x < 0))).seq
    ((read_digits x.natAbs).seq ((skipped y).seq (skipped a)))) tail
  rw [WordReader.input,show width x y a - (-1 : ℤ).natAbs.size =
    x.natAbs.size+((y.natAbs.size+1)+(a.natAbs.size+1)) by
      rw [show (-1 : ℤ).natAbs.size = 1 from rfl]; simp only [width,EncodingSize.integer_eq]; omega,
    show 3*width x y a+4 = 1+(5+(3*x.natAbs.size+1+
      ((2+(3*y.natAbs.size+1))+(2+(3*a.natAbs.size+1))))) by
        simp only [width,EncodingSize.integer_eq]; omega]
  simpa only [minus,input,integer,List.cons_append,List.nil_append,zeros,List.replicate_add] using h

end FlatnessBits.OperandPad
