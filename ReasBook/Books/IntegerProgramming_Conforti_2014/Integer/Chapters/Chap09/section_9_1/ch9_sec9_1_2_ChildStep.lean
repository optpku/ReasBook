/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildAnswers

namespace FlatnessBits.ChildStep
open BranchSearch BitRoutine FieldBranch ChildChoice ChildAnswers Binary
variable {m n : ℕ}

/-- A stage can end immediately with a point or prepare the shared data of
the textbook split. The empty polyhedron needs no direction. -/
def Ready (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (xs : Bits) :=
  (∃ z : IntegralPointCertificate (rational_matrix_polyhedron A b),
    xs = false :: vector z.val) ∨
  ∃ w, xs = true :: w ∧
    ((rational_matrix_polyhedron A b = ∅ ∧ w = frame []) ∨
      ∃ d, DescentControl.Eligible A b d ∧ w = DescentShared.raw A b d)

def Prepares (n : ℕ) (g : BitRoutine) :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ xs, g.Emits (system A b) xs ∧ Ready A b xs

def continueWith (n : ℕ) (f : BitRoutine) :=
  branch (tag false MatrixCommit.copyBits) (ChildAnswers.resume n f)

theorem resumed {f : BitRoutine} (hf : Solves n f)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) {xs : Bits} (hs : Ready A b xs) :
    ∃ y, (continueWith n f).Emits xs y ∧ Correct A b y := by
  rcases hs with ⟨z,rfl⟩ | ⟨w,rfl,hw⟩
  · exact ⟨_,selected _ _ false (tagged false (MatrixCommit.copy_spec _)),.inl ⟨z,rfl⟩⟩
  · have h : ∃ y, (ChildAnswers.resume n f).Emits w y ∧ Correct A b y := by
      rcases hw with ⟨he,rfl⟩ | ⟨d,hd,rfl⟩
      · exact ChildAnswers.empty hf A b he
      · exact projected hf A b hc d hd
    obtain ⟨y,hy,hr⟩ := h
    exact ⟨y,selected _ _ true hy,hr⟩

theorem step {g f : BitRoutine} (hg : Prepares n g) (hf : Solves n f) :
    Solves (n+1) (g.seq (continueWith n f)) := by
  intro m A b hc
  obtain ⟨xs,hx,hs⟩ := hg A b hc
  obtain ⟨y,hy,hr⟩ := resumed hf A b hc hs
  rcases hr with ⟨z,rfl⟩ | ⟨hn,rfl⟩
  · exact .inl ⟨z,chain hx hy⟩
  · exact .inr ⟨hn,chain hx hy⟩

end FlatnessBits.ChildStep
