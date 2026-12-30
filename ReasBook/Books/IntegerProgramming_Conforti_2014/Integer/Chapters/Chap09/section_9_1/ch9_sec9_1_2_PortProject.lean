/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortCut
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathCarry

namespace FlatnessBits.PortProject
open Binary BranchTape LiftPath BitRoutine
open ResidualStorage (record)
variable {k n : ℕ}

def pair (r : Residual n) : PortBatch.Pair :=
  (r.s.encode, ResidualPath.encode r.path ++ ResidualFrame.pack r.ellipsoid)

def packets (rs : Queue n) := PortBatch.pack (rs.map pair)

def stitched (p : LiftPath.Path n k) (rs : Queue n) :=
  PortBatch.put (ResidualPath.encode p) (rs.map pair)

theorem arranged (p : LiftPath.Path n k) (rs : Queue n) :
    stitched p rs = rs.flatMap (fun r => frame (record (PathJoin.attach p r))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,← ih]
    unfold stitched
    simp only [List.map_cons, pair, PortBatch.put, PathJoin.attach, record,
      PathCarry.join, List.append_assoc]

theorem emit (p : LiftPath.Path n k) (rs : Queue n) (i : ℕ) (h : rs.length ≤ i) :
    (PortBatch.loop i).Emits (frame (ResidualPath.encode p) ++ packets rs) (stitched p rs) :=
  PortBatch.fill _ _ _ (by rwa [List.length_map])

def saved (k : ℕ) := FieldOps.drop.seq ((PortIndex.routine k).seq PortCut.unary)

theorem savedPath (r : Residual k) (d : Bits) :
    (saved k).Emits (frame d ++ record r) (ResidualPath.encode r.path) := by
  have h := PortIndex.parsed r []
  rw [List.append_nil] at h
  exact chain (FieldOps.dropped _ _) (chain h (PortCut.strip _ _))

def clean (k : ℕ) := (PortCut.systemOnly k).tail

theorem cleaned (r : Residual k) (d : Bits) :
    (clean k).Emits (frame d ++ record r) (frame d ++ r.s.encode) := by
  rw [record,List.append_assoc]
  exact second _ (PortCut.prefixOnly _ r.path.dimension _)

/-- Project a clean system, then insert the saved parent path in each child.
The projection routine has no access to the parent reconstruction data. -/
def machine (k i : ℕ) (project : BitRoutine) :=
  duplicate.seq (((clean k).seq project).tail.seq
    ((head true (saved k)).seq (PortBatch.loop i)))

theorem produced (r : Residual k) (d : Bits) (rs : Queue r.s.n) {i : ℕ}
    (hl : rs.length ≤ i) {project : BitRoutine}
    (hp : project.Emits (frame d ++ r.s.encode) (packets rs)) :
    (machine k i project).Emits (frame d ++ record r) (stitched r.path rs) :=
  chain (dup _) (chain (second _ (chain (cleaned r d) hp))
    (chain (first true _ (savedPath r d)) (emit r.path rs i hl)))

end FlatnessBits.PortProject
