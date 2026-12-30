/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerColumns

namespace FlatnessBits.LayerSplit
open Binary BitRoutine LayerColumns BranchSearch
variable {m n : ℕ}
open Stream LayerStream

def split (a b : BitRoutine) :=
  duplicate.seq (b.tail.seq (head true a))

theorem emit {a b : BitRoutine} {x y z : Bits} (ha : a.Emits x y) (hb : b.Emits x z) :
    (split a b).Emits x (frame y ++ z) :=
  chain (dup _) (chain (second _ hb) (first true _ ha))

def matrix (n : ℕ) := split (take (reduce n)) (pass (ignoreSquare n))

theorem header (c : Cut n) (tail : Bits) :
    (matrix n).Emits (LayerColumns.data c.T ++ tail) (frame (ResidualPath.rows c.D) ++ tail) := by
  have h : (ResidualPath.rows c.D).length ≤ (LayerColumns.data c.T).length := by
    rw [ResidualPath.rows_length, volume]
    exact Nat.mul_le_mul_left _ (LayerImages.tail_size c)
  exact emit (taken (reduced c) h tail) (passed (skipped c) (Nat.zero_le _) tail)

def translation (n : ℕ) :=
  split (take (ignoreZ ⊙ₛ repeatB SwapField.echo (n + 1)))
    (pass (ignoreZ ⊙ₛ repeatB ignoreZ (n + 1)))

theorem origin (j : ℤ) (z : Fin (n + 1) → ℤ) (tail : Bits) :
    (translation n).Emits (integer j ++ vector z ++ tail) (frame (vector z) ++ tail) := by
  have h : ([] ++ vector z).length ≤ (integer j ++ vector z).length := by
    simp only [List.nil_append,List.length_append]; omega
  exact emit (taken ((ignored j).seq (copyVec z)) h tail)
    (passed ((ignored j).seq (ignoreVec z)) (Nat.zero_le _) tail)

def systemPair (n : ℕ) :=
  split (PortCut.systemOnly n) ((PortSuffix.reader n).seq PortCut.unary)

theorem fields (s : SystemReader.Input) (hn : s.n ≤ n) (tail : Bits) :
    (systemPair n).Emits (s.encode ++ tail) (frame s.encode ++ tail) := by
  obtain ⟨_,_,_,h⟩ := PortSuffix.execution s hn tail
  exact emit (PortCut.prefixOnly s hn tail) (chain ⟨_,h⟩ (PortCut.strip _ _))

def record (n : ℕ) := (translation n).seq (systemPair n).tail

theorem decoded (j : ℤ) (z : Fin (n + 1) → ℤ) (s : SystemReader.Input) (hn : s.n ≤ n)
    (tail : Bits) :
    (record n).Emits (integer j ++ vector z ++ s.encode ++ tail)
      (frame (vector z) ++ (frame s.encode ++ tail)) := by
  rw [List.append_assoc]
  exact chain (origin j z _) (second _ (fields s hn tail))

end FlatnessBits.LayerSplit
