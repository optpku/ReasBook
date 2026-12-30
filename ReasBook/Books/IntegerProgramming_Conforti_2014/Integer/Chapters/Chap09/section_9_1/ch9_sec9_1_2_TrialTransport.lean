/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SimplexNormalize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameRounding

namespace FlatnessBits.TrialTransport
open Binary BitRoutine VertexQuotient SimplexScore FrameDet FlatnessGeometry
open RowArithmetic (gather gathered)
open GraphJoin (together erase concat)
open scoped Matrix
attribute [local irreducible] VertexDeterminant.coordinate GaugeProduct.sum SimplexRows.dot
variable {n : ℕ}

def plus (f g : BitRoutine) := GaugeProduct.sum ![f,g]

theorem added {f g : BitRoutine} {s : Bits} {x y : ℚ}
    (hx : f.Emits s (rational x)) (hy : g.Emits s (rational y)) :
    (plus f g).Emits s (rational (x+y)) := by
  have h : ∀ i : Fin 2, (![f,g] i).Emits s (rational (![x,y] i)) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    GaugeProduct.summed _ ![x,y] h

variable (C : Matrix (Fin n) (Fin n) ℚ) (a u : Point n) (z : Frame n)

def coefficient (i j : Fin n) :=
  VertexDeterminant.coordinate (table n).transpose (fun k => literal (innerMatrix C i k)) j

def center (i : Fin n) :=
  plus (base i) (SimplexRows.dot (table n i) (fun k => literal (a k)))

theorem translated (i : Fin n) : (center a i).Emits (data u z)
    (rational ((u + FrameDet.matrix u z *ᵥ a) i)) :=
  added (anchor u z i) (SimplexRows.evaluated _ _ (FrameDet.matrix u z i) a
    (reads u z i) (fun _ => constantQ _ _))

theorem transformed (hd : IsUnit (FrameDet.matrix u z).det) (i j : Fin n) :
    (coefficient C i j).Emits (data u z)
      (rational ((innerMatrix C * Checked.shapeInverse (FrameDet.matrix u z)) i j)) := by
  let B := FrameDet.matrix u z
  have ht : IsUnit B.transpose.det := by rw [Matrix.det_transpose]; exact hd
  have eq : (innerMatrix C * Checked.shapeInverse B) i j =
      (Checked.shapeInverse B.transpose *ᵥ innerMatrix C i) j := by
    apply mul_right_cancel₀ hd.ne_zero
    have e := CramerIdentity.entry B.transpose (innerMatrix C i) j ht
    rw [Matrix.det_transpose] at e
    exact (CramerIdentity.transposed B (innerMatrix C i) j hd).trans e.symm
  rw [eq]
  exact VertexDeterminant.solved (table n).transpose B.transpose
    (fun i j => reads u z j i) _ (innerMatrix C i) (fun _ => constantQ _ _) ht j

def header (n : ℕ) := erase.seq (AttachWord.routine (natural n ++ natural n))
def write := together (together (header n)
  (gather (fun i => VertexFields.plain (coefficient C i)) (List.finRange n)))
  (VertexFields.plain (center a))

theorem emitted (hd : IsUnit (FrameDet.matrix u z).det) :
    (write C a).Emits (data u z) (system (innerMatrix C * Checked.shapeInverse (FrameDet.matrix u z))
      (u + FrameDet.matrix u z *ᵥ a)) := by
  have he : erase.Emits (data u z) [] := ⟨1,rfl⟩
  have hh : (header n).Emits (data u z) (natural n ++ natural n) := by
    simpa only [List.append_nil] using chain he (AttachWord.emits (natural n ++ natural n) [])
  rw [system,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat hh (gathered _ _ _ (fun i =>
    VertexFields.packed _ _ (transformed C u z hd i))))
    (VertexFields.packed _ _ (translated a u z))

end FlatnessBits.TrialTransport
