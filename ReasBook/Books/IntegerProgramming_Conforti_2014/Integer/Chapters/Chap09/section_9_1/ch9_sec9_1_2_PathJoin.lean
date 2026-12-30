/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrontierFinish

/-! Exercise 9.10. Append a parent's recovery path to each child path.
Every child stores its own copy of the parent substitutions. -/
namespace FlatnessBits.LiftPath.Path
variable {m n k : ℕ}

def join {m n k : ℕ} (p : Path m n) (q : Path k m) : Path k n :=
  match p with
  | .stop => q
  | .step D o r => .step D o (join r q)

theorem join_size (p : Path m n) (q : Path k m) :
    (p.join q).size = p.size + q.size := by
  induction p with
  | stop => rw [join, size, Nat.zero_add]
  | step D o r ih => simp only [join, size, ih, Nat.add_assoc]

theorem join_apply (p : Path m n) (q : Path k m) (z : Fin k → ℤ) :
    (p.join q).apply z = p.apply (q.apply z) := by
  induction p with
  | stop => rw [join, apply]
  | step D o r ih => rw [join, apply, ih, apply]

end FlatnessBits.LiftPath.Path

namespace FlatnessBits.PathJoin
open LiftPath
variable {m n : ℕ}

def attach (p : LiftPath.Path m n) (r : Residual m) : Residual n :=
  ⟨r.s, r.ellipsoid, p.join r.path⟩

theorem region (p : LiftPath.Path m n) (rs : List (Residual m)) :
    FrontierFinish.region (rs.map (attach p)) = p.apply '' FrontierFinish.region rs := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨r.path.apply z, Set.mem_iUnion₂.mpr ⟨r, hr, z, hz, rfl⟩,
      (p.join_apply r.path z).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact Set.mem_iUnion₂.mpr ⟨attach p r, List.mem_map_of_mem hr, z, hz, p.join_apply r.path z⟩

theorem amount (p : LiftPath.Path m n) (rs : List (Residual m)) :
    FrontierFinish.amount (rs.map (attach p)) =
      rs.length * p.size + FrontierFinish.amount rs := by
  induction rs with
  | nil => simp [FrontierFinish.amount]
  | cons r rs ih =>
    rw [List.map_cons, FrontierFinish.amount, ih, List.length_cons, Nat.succ_mul,
      FrontierFinish.amount]
    have h : (attach p r).costSize = p.size + r.costSize := by
      simp only [attach, Residual.costSize, Path.join_size, Nat.add_assoc]
    rw [h]
    omega

end FlatnessBits.PathJoin
