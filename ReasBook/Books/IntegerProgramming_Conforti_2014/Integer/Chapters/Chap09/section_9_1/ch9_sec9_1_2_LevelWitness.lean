/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelFixed

namespace FlatnessBits.LevelWitness
open BranchSearch Binary Polynomial
variable {m n : ℕ}

open BitRoutine FieldBranch FieldOps LiftPath PortProject

def extract := (drop.seq peek).seq (LayerStream.take (Stream.repeatB SwapField.echo 1))
def machine := LayerUnpack.inspect.seq
  (branch (tag true GraphJoin.erase) (tag false extract))

theorem encoded (p : LiftPath.Path 0 1) : ResidualPath.encode p = vector (p.apply 0) := by
  cases p with
  | step D o r =>
    cases r
    have h : ResidualPath.rows D = [] := by
      simp [ResidualPath.rows,vector]
    simp [ResidualPath.encode,h,LiftPath.Path.apply,restore]

theorem origin (r : Residual 1) (hr : r.s.n = 0) :
    ResidualPath.encode r.path = vector (r.path.apply 0) := by
  generalize r.path = p
  generalize r.s.n = k at hr p
  subst k
  exact encoded p

theorem extracted (xs tail z : Bits) (p : Fin 1 → ℤ) :
    extract.Emits (frame xs ++ (frame (vector p ++ z) ++ tail)) (vector p) :=
  chain (chain (dropped _ _) (peeked _ _))
    (LayerStream.taken (LayerColumns.copyVec p) le_rfl z)

theorem empty : machine.Emits [] [true] :=
  chain (LayerUnpack.inspected []) (selected _ _ false (tagged true ⟨1,rfl⟩))

theorem firstPoint (r : Residual 1) (rs : List (Residual 1)) (hr : r.s.n = 0) :
    machine.Emits (packets (r::rs)) (false :: vector (r.path.apply 0)) := by
  refine chain (LayerUnpack.inspected _) ?_
  have h : (!(packets (r::rs)).isEmpty) = true := by
    simp only [packets,List.map_cons,pair,PortBatch.pack]
    cases r.s.encode <;> rfl
  rw [h]
  refine selected _ _ true (tagged false ?_)
  simp only [packets,List.map_cons,pair,PortBatch.pack,origin r hr]
  exact extracted _ _ _ _

theorem member (r : Residual 1) (h : r.ready) (he : r.s.n = 0) :
    r.path.apply 0 ∈ r.image := by
  refine ⟨0,?_,rfl⟩
  obtain ⟨x,hx⟩ := h.2.1.mono interior_subset
  have e : (Int.cast ∘ (0 : Fin r.s.n → ℤ) : Fin r.s.n → ℝ) = x := by
    funext i
    have := i.isLt
    omega
  change Int.cast ∘ (0 : Fin r.s.n → ℤ) ∈ rational_matrix_polyhedron r.s.A r.s.b
  rwa [e]

end FlatnessBits.LevelWitness
