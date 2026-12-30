/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlatLookup

/-! Binary addresses for the row-major input. All three expansions are
bounded by the data already present on the tape. -/
namespace FlatnessBits.FieldOffset
open QueueCount BitRoutine
attribute [local irreducible] QueueCount.unary QueueCount.product FlatLookup.routine

def address (j i n : ℕ) (xs : Bits) := natural j ++ (natural i ++ (natural n ++ xs))

theorem carry {p : BitRoutine} {x y : Bits} (a : ℕ) (h : p.Emits x y) :
    p.tail.Emits (natural a ++ x) (natural a ++ y) := by
  rw [FramePair.natural_frame]
  exact second _ h

def offset :=
  (unary 0).tail.tail.seq ((unary 0).tail.seq
    (product.tail.seq ((unary 0).seq FlatLookup.routine)))

theorem offset_ok (j i n : ℕ) (xs y : Bits) (hi : i ≤ xs.length) (hn : n ≤ xs.length)
    (hj : j ≤ xs.length) (hm : i * n ≤ xs.length)
    (h : FlatLookup.routine.Emits (FlatLookup.input j i (i * n) xs) y) :
    offset.Emits (address j i n xs) y := by
  have ha := expand 0 n xs (by omega)
  have hb := expand 0 i (marks n ++ false :: xs) (by
    rw [List.length_append,List.length_cons]; omega)
  have hc := expand 0 j (tape i (i * n) xs) (by
    simp only [tape,List.length_append,List.length_cons]; omega)
  exact chain (carry j (carry i ha)) (chain (carry j hb)
    (chain (carry j (counts i n xs hm)) (chain hc h)))

theorem read (j i n : ℕ) (qs : List ℚ) (q : ℚ) (tail : Bits)
    (he : qs.length = i * n + j)
    (hi : i ≤ (qs.flatMap rational ++ (rational q ++ tail)).length)
    (hn : n ≤ (qs.flatMap rational ++ (rational q ++ tail)).length) :
    offset.Emits (address j i n (qs.flatMap rational ++ (rational q ++ tail))) (rational q) := by
  have hl : qs.length ≤ (qs.flatMap rational).length := by
    clear he hi hn
    induction qs with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append,rational_length]
      omega
  refine offset_ok _ _ _ _ _ hi hn ?_ ?_ (FlatLookup.emits _ _ _ qs q tail he) <;>
    rw [List.length_append] <;> omega

def cell := FieldOps.drop.tail.tail.seq offset
def query (j i : ℕ) (xs : Bits) := natural j ++ (natural i ++ xs)

theorem cell_ok {j i m n : ℕ} {xs y : Bits} (h : offset.Emits (address j i n xs) y) :
    cell.Emits (query j i (natural m ++ natural n ++ xs)) y := by
  have hd := FieldOps.dropped m.bits (natural n ++ xs)
  rw [← FramePair.natural_frame] at hd
  rw [List.append_assoc]
  exact chain (carry j (carry i hd)) h

end FlatnessBits.FieldOffset
