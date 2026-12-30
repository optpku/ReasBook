/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowLabels
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionFold

namespace FlatnessBits.RowArithmetic
open Binary BitRoutine GraphJoin Stream Polynomial
variable {x : Bits} {a b : BitRoutine} {u v : ℤ}

def small (p : Block) : BitRoutine :=
  ⟨program p,fun l => 2*l+2,⟨2*X+2,by intro l; simp⟩⟩

theorem reads {p : Block} {y : Bits} (h : Reads p x y) (hl : y.length ≤ x.length+1) :
    (small p).Emits x y := by
  have e := h.exact_run []
  rw [List.append_nil] at e
  refine ⟨_,run_mono e ?_⟩
  change 1+x.length+y.length ≤ 2*x.length+2
  omega

def num := small (copyBit ⊙ₛ copyNat ⊙ₛ skipNat)
def den := small (dropBit ⊙ₛ skipNat ⊙ₛ emitBit false ⊙ₛ copyNat)

theorem numerator (q : ℚ) : num.Emits (rational q) (integer q.num) := by
  apply reads
  · simpa only [List.append_nil,integer,rational,List.singleton_append,List.cons_append] using
      (copy_bit (decide (q.num < 0))).seq ((copy_nat q.num.natAbs).seq (skip_nat q.den))
  · simp [rational]
    omega

theorem denominator (q : ℚ) : den.Emits (rational q) (integer q.den) := by
  apply reads
  · simpa [integer,rational] using (drop_bit (decide (q.num < 0))).seq
      ((skip_nat q.num.natAbs).seq ((emit_bit false).seq (copy_nat q.den)))
  · simp [integer,rational]
    omega

def constInt (z : ℤ) := erase.seq (AttachWord.routine (integer z))

theorem constant (z : ℤ) (w : Bits) : (constInt z).Emits w (integer z) := by
  have h : erase.Emits w [] := ⟨1,rfl⟩
  simpa only [List.append_nil,constInt] using chain h (AttachWord.emits (integer z) [])

def mul (a b : BitRoutine) :=
  (together b a).seq ((AttachWord.routine (integer 0)).seq BasisProducts.multiply)

theorem multiplied (ha : a.Emits x (integer u)) (hb : b.Emits x (integer v)) :
    (mul a b).Emits x (integer (u*v)) :=
  chain (concat hb ha) (chain (AttachWord.emits _ _) (BasisProducts.multiply_spec u v))

def sub (a b : BitRoutine) :=
  (together a (together b (constInt 1))).seq SignedRow.program

theorem subtracted (ha : a.Emits x (integer u)) (hb : b.Emits x (integer v)) :
    (sub a b).Emits x (integer (u-v)) := by
  simpa only [one_mul,sub] using chain (concat ha (concat hb (constant 1 _)))
    (SignedRow.emits u v 1)

def gather {α : Type} (f : α → BitRoutine) : List α → BitRoutine
  | [] => erase
  | i :: is => together (f i) (gather f is)

theorem gathered {α : Type} (f : α → BitRoutine) (g : α → Bits) (is : List α)
    (h : ∀ i, (f i).Emits x (g i)) : (gather f is).Emits x (is.flatMap g) := by
  induction is with
  | nil => exact ⟨1,rfl⟩
  | cons i is ih => exact concat (h i) ih

end FlatnessBits.RowArithmetic
