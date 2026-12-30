/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StageFlat

namespace FlatnessBits.StageSelect
open BitRoutine Binary GraphJoin FieldBranch FieldOps ChildStep
open DescentControl (Eligible)
variable {m n : ℕ}

/-- Required output of the projection stage, before any recursive calls. -/
def Projects (n : ℕ) (g : BitRoutine) : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    g.Emits (DirectionBits.input A b d) (DescentShared.raw A b d)

def checkTag := together (peek.seq ChildRestore.flag) MatrixCommit.copyBits

theorem checked (x s : Bits) (v : Bool) :
    checkTag.Emits (frame (v :: x) ++ s) (v :: (frame (v :: x) ++ s)) := by
  have h : ChildRestore.flag.Emits (v :: x) [v] := by
    apply selected
    cases v <;> exact tagged _ (a := erase) ⟨1,rfl⟩
  exact concat (chain (peeked _ _) h) (MatrixCommit.copy_spec _)

def action (g : BitRoutine) :=
  branch peek ((head true ChildRestore.strip).seq (tag true g))

def full (flat g : BitRoutine) :=
  (duplicate.seq (head true flat)).seq (checkTag.seq (action g))

theorem handled {flat g : BitRoutine} (hf : StageFlat.Correct (n+1) flat)
    (hg : Projects n g) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ y, (full flat g).Emits (system A b) y ∧ Ready A b y := by
  obtain ⟨c,he⟩ := hf A b hi hc
  have h := chain (dup (system A b)) (first true (system A b) he)
  cases c with
  | inl z =>
    refine ⟨false :: vector z.val,?_,.inl ⟨z,rfl⟩⟩
    exact chain h (chain (checked (vector z.val) (system A b) false) (selected _ _ false (peeked _ _)))
  | inr d =>
    have hd : Eligible A b d.val := .inr ⟨d,rfl⟩
    have hs : ChildRestore.strip.Emits (true :: vector d.val) (vector d.val) :=
      selected _ _ true (MatrixCommit.copy_spec _)
    have hu := chain (first true (system A b) hs) (tagged true (hg A b hc d.val hd))
    refine ⟨true :: DescentShared.raw A b d.val,?_,.inr ⟨_,rfl,.inr ⟨_,hd,rfl⟩⟩⟩
    exact chain h (chain (checked (vector d.val) (system A b) true) (selected _ _ true hu))

end FlatnessBits.StageSelect
