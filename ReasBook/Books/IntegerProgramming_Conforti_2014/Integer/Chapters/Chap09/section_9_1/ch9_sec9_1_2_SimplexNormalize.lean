/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SimplexRows

namespace FlatnessBits.SimplexNormalize
open Binary BitRoutine FieldOps GraphJoin FrameDet SimplexRows RowArithmetic
open RecordBroadcast (each traverse)
open OperandBundle (paired fork)
open MatrixCommit (copyBits copy_spec)
open scoped Matrix
attribute [local irreducible] SimplexPick.select row rhs
variable {m n : ℕ}

def header (n : ℕ) := together (drop.seq (small Stream.copyNat))
  (erase.seq (AttachWord.routine (natural n)))

def visit (n : ℕ) (f : BitRoutine) := (VertexRows.broadcast n drop).seq (each f)
def reduce (n : ℕ) := together (together (header n) (visit n (row n))) (visit n (rhs n))
def routine (n : ℕ) := (fork (SimplexPick.select n) copyBits).seq (fork peek (reduce n))

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (u : Point n) (z : Frame n)

theorem dimensions : (header n).Emits (packet u z (system A b)) (natural m ++ natural n) := by
  have h := dropped (SimplexScore.data u z) (system A b)
  have hs : (small Stream.copyNat).Emits (system A b) (natural m) := by
    rw [system,List.append_assoc,List.append_assoc]
    exact CutChild.copy_size _ _
  have he : erase.Emits (packet u z (system A b)) [] := ⟨1,rfl⟩
  refine concat (chain h hs) ?_
  simpa only [List.append_nil] using chain he (AttachWord.emits (natural n) [])

theorem visited (g : Fin m → Bits) {f : BitRoutine}
    (h : ∀ i, f.Emits (RowFamily.record (packet u z (system A b)) i) (g i)) :
    (visit n f).Emits (packet u z (system A b)) ((List.finRange m).flatMap g) :=
  chain (VertexRows.records A b (dropped _ _)) (traverse _ _ _ h)

theorem transformed : (reduce n).Emits (packet u z (system A b))
    (system (A * FrameDet.matrix u z) (b - A *ᵥ u)) := by
  conv => rhs; rw [system,rationals,List.ofFn_eq_map,List.flatMap_map,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat (dimensions A b u z) (visited A b u z _ (rows A b u z)))
    (visited A b u z _ (translated A b u z))

def output := packet u z (system (A * FrameDet.matrix u z) (b - A *ᵥ u))

theorem emitted (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ u z, IsUnit (FrameDet.matrix u z).det ∧
      FrameBody.Normal (rational_matrix_polyhedron (A * FrameDet.matrix u z) (b - A *ᵥ u)) ∧
      (routine n).Emits (system A b) (output A b u z) := by
  obtain ⟨x,hx,w,hw,he⟩ := SimplexPick.selected A b hi hc
  obtain ⟨hd,hn⟩ := FrameBody.normalize A b x w hi hc hx hw
  exact ⟨x,w,hd,hn,chain (paired he (copy_spec _)) (paired (peeked _ _) (transformed A b x w))⟩

end FlatnessBits.SimplexNormalize
