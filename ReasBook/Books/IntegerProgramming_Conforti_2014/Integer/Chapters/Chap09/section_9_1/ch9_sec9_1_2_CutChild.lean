/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutEquation

namespace FlatnessBits.CutChild
open Binary BitRoutine RowArithmetic GraphJoin BranchSearch Stream
open CutAffine LevelDispatch CutRows CutEquation
open DescentPacket (wrap framed)
attribute [local irreducible] visit row offset translation
variable {m n : ℕ}

def header (n : ℕ) := together (sys.seq (small copyNat))
  (erase.seq (AttachWord.routine (natural n)))

def reduced (n : ℕ) :=
  together (together (header n) (visit n (row n))) (visit n (offset n))

def routine (n : ℕ) :=
  together ((vec (translation (n := n))).seq (wrap false)) ((reduced n).seq (wrap false))

theorem copy_size (m : ℕ) (xs : Bits) :
    (small copyNat).Emits (natural m ++ xs) (natural m) := by
  refine ⟨_,run_mono ((copy_nat m).exact_run xs) ?_⟩
  change _ ≤ 2 * (_ ++ _ : Bits).length + 2
  rw [List.length_append]
  omega

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
  (d : Fin (n + 1) → ℤ) (j : ℤ)

theorem dimensions : (header n).Emits (entry A b d j) (natural m ++ natural n) := by
  have h := source A b d j
  rw [system,List.append_assoc,List.append_assoc] at h
  have he : erase.Emits (entry A b d j) [] := ⟨1,rfl⟩
  refine concat (chain h (copy_size m _)) ?_
  simpa only [List.append_nil] using chain he (AttachWord.emits (natural n) [])

theorem constraints : (reduced n).Emits (entry A b d j)
    (system ((makeCut d 0 0).childA A) ((makeCut d 0 0).childb A b j)) := by
  rw [system,rationals,List.ofFn_eq_map,List.flatMap_map,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat (dimensions A b d j)
    (visited A b d j _ (row_ok A b d j))) (visited A b d j _ (offset_ok A b d j))

theorem written : (routine n).Emits (entry A b d j)
    (PortBatch.pack [DescentShared.pair (makeCut d 0 0) A b j]) := by
  rw [DescentShared.pair,PortBatch.pack,PortBatch.pack,List.append_nil]
  exact concat (chain (collected _ _ (translated A b d j)) (framed _))
    (chain (constraints A b d j) (framed _))

end FlatnessBits.CutChild
