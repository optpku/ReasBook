/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerUnpack

namespace FlatnessBits.LayerShare
open Binary BitRoutine LayerColumns BranchSearch
variable {m n : ℕ}
open FieldBranch LayerUnpack
open LayerBatch (Record)

def finish (n i : ℕ) :=
  PortBatch.guard.seq
    (branch (FieldOps.drop.seq (DescentPacket.wrap false)) (loop n i).tail)

theorem framed (p : Bits) (rs : List (Record n)) (h : Good rs) (i : ℕ) (hi : rs.length ≤ i) :
    (finish n i).Emits (frame p ++ rs.flatMap plain) (DescentShared.share p (rs.map pair)) := by
  refine chain (PortBatch.checked _ _) ?_
  cases rs with
  | nil => exact selected _ _ false (chain (FieldOps.dropped p []) (DescentPacket.framed []))
  | cons r rs =>
    rw [List.flatMap_cons,present]
    exact selected _ _ true (second p (decoded (r::rs) h i hi))

def read (n i : ℕ) :=
  inspect.seq (branch (DescentPacket.wrap false) ((LayerSplit.matrix n).seq (finish n i)))

def input : ProjectedLayers.Result n → Bits
  | none => []
  | some (c,rs) => LayerColumns.data c.T ++ rs.flatMap plain

def output : ProjectedLayers.Result n → Bits
  | none => frame []
  | some (c,rs) => DescentShared.share (ResidualPath.rows c.D) (rs.map pair)

theorem missing (n i : ℕ) : (read n i).Emits [] (frame []) :=
  chain (inspected []) (selected _ _ false (DescentPacket.framed []))

theorem not_empty (c : Cut n) (t : Bits) : (!(LayerColumns.data c.T ++ t).isEmpty) = true := by
  rw [LayerColumns.data,List.ofFn_succ,List.flatMap_cons,vector,List.ofFn_succ,List.flatMap_cons]
  rfl

theorem written (c : Cut n) (rs : List (Record n)) (h : Good rs) (i : ℕ) (hi : rs.length ≤ i) :
    (read n i).Emits (input (some (c,rs))) (output (some (c,rs))) := by
  rw [input,output,read]
  refine chain (inspected _) ?_
  rw [not_empty]
  exact selected _ _ true (chain (LayerSplit.header c _) (framed _ rs h i hi))

theorem size (rs : List (Record n)) :
    (rs.flatMap plain).length ≤ 2 * LayerBatch.mass rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    obtain ⟨j,z,xs⟩ := r
    simp only [plain,List.flatMap_cons,List.length_append,LayerBatch.mass,
      RestoreSize.vector_bits,integer,List.length_cons,natural_length,EncodingSize.integer_eq]
    omega

theorem bound (r : ProjectedLayers.Result n) :
    (input r).length ≤ 2 * ProjectedLayers.payload r := by
  rcases r with _ | ⟨c,rs⟩
  · exact le_rfl
  rw [input,List.length_append,LayerColumns.volume,ProjectedLayers.payload,Nat.mul_add]
  exact Nat.add_le_add le_rfl (size rs)

end FlatnessBits.LayerShare
