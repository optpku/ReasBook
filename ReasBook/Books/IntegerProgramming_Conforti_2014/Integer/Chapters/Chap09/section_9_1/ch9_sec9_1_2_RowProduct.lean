/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerElim

namespace FlatnessBits.RowProduct
open Binary GraphJoin FieldBranch BitRoutine FieldOps
open DescentPacket (wrap framed)
open PortBatch (pack)
open RecordBroadcast (each traverse)
variable {α β : Type}

def items (a : α → Bits) (xs : List α) := xs.flatMap (frame ∘ a)
def pairs (a : α → Bits) (xs : List α) : List PortBatch.Pair :=
  xs.map fun i => ([],a i)

def mark := each (tag false (wrap false))

theorem packed (a : α → Bits) (xs : List α) :
    mark.Emits (items a xs) (pack (pairs a xs)) := by
  have e : pack (pairs a xs) = xs.flatMap (fun i => false :: frame (a i)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [show pairs a (i::xs) = ([],a i)::pairs a xs by rfl,pack,ih]
      rfl
  rw [e]
  exact traverse a _ xs (fun i => tagged false (framed _))

theorem copies (a : α → Bits) (xs : List α) (p : Bits) :
    JobProgram.machine.Emits (frame p ++ pack (pairs a xs))
      (items (fun i => frame p ++ a i) xs) := by
  simpa only [DescentWriter.put,pairs,List.flatMap_map,Function.comp_def,
    List.append_nil,items] using JobProgram.writes p (pairs a xs)

def swap := together (drop.seq (wrap false)) peek
def inner (f : BitRoutine) := swap.seq (JobProgram.machine.seq (each f))

theorem inside (a : β → Bits) (ys : List β) (x : Bits) {f : BitRoutine} (g : β → Bits)
    (h : ∀ j, f.Emits (frame x ++ a j) (g j)) :
    (inner f).Emits (frame (pack (pairs a ys)) ++ x) (ys.flatMap g) := by
  have hs : swap.Emits (frame (pack (pairs a ys)) ++ x) (frame x ++ pack (pairs a ys)) :=
    concat (chain (dropped _ _) (framed _)) (peeked _ _)
  exact chain hs (chain (copies a ys x) (traverse _ _ ys h))

def cross (f : BitRoutine) :=
  JobProgram.machine.seq (each (inner f))

theorem crossed (a : α → Bits) (b : β → Bits) (xs : List α) (ys : List β)
    {f : BitRoutine} (g : α → β → Bits) (h : ∀ i j, f.Emits (frame (a i) ++ b j) (g i j)) :
    (cross f).Emits (frame (pack (pairs b ys)) ++ pack (pairs a xs))
      ((xs ×ˢ ys).flatMap (fun ij => g ij.1 ij.2)) := by
  have e : (xs ×ˢ ys).flatMap (fun ij => g ij.1 ij.2) =
      xs.flatMap (fun i => ys.flatMap (g i)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.product_cons,List.flatMap_append,List.flatMap_map,ih,List.flatMap_cons]
  rw [e]
  exact chain (copies a xs _) (traverse _ _ xs (fun i => inside b ys (a i) (g i) (h i)))

end FlatnessBits.RowProduct
