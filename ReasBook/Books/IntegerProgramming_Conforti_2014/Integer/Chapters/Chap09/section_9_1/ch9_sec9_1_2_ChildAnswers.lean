/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildImages

namespace FlatnessBits.ChildAnswers
open Binary BitRoutine FieldBranch BranchSearch ChildChoice
open ChildImages (batch)
variable {m n : ℕ} {f : BitRoutine}

def Correct (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (w : Bits) :=
  (∃ z : IntegralPointCertificate (rational_matrix_polyhedron A b), w = false :: vector z.val) ∨
  (¬ contains_integral_point (rational_matrix_polyhedron A b) ∧ w = [true])

def finish (n : ℕ) (f : BitRoutine) := (batch n f).seq pick

theorem answer (hf : Solves n f) (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) {d : Fin (n+1) → ℤ} {xs : Bits}
    (h : LayerWireCover.Cover A b d xs) :
    ∃ y, (finish n f).Emits xs y ∧ Correct A b y := by
  obtain ⟨w,hw,hr⟩ := ChildImages.covered hf A b h
  rcases chosen hr with ⟨z,hz,he⟩ | ⟨h0,he⟩
  · exact ⟨_,chain hw he,.inl ⟨⟨z,hz⟩,rfl⟩⟩
  · refine ⟨_,chain hw he,.inr ⟨?_,rfl⟩⟩
    rw [contains_integral_point_iff]
    rintro ⟨z,hz⟩
    have hm : z ∈ points A b := hz
    rw [h0] at hm
    exact hm

def resume (n : ℕ) (f : BitRoutine) := JobShared.dispatch (finish n f)

theorem projected (hf : Solves n f) (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : Fin (n+1) → ℤ) (hd : DescentControl.Eligible A b d) :
    ∃ y, (resume n f).Emits (DescentShared.raw A b d) y ∧ Correct A b y := by
  obtain ⟨y,hy,hr⟩ := answer hf A b (LayerWireCover.covered A b hc d hd)
  exact ⟨_,JobShared.delivered A b d hy,hr⟩

theorem empty (hf : Solves n f) (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) (he : rational_matrix_polyhedron A b = ∅) :
    ∃ y, (resume n f).Emits (frame []) y ∧ Correct A b y := by
  have h : LayerWireCover.Cover A b 0 [] :=
    .inl ⟨rfl,by ext z; simp [points,he]⟩
  obtain ⟨y,hy,hr⟩ := answer hf A b h
  exact ⟨_,chain (JobProgram.writes [] []) hy,hr⟩

end FlatnessBits.ChildAnswers
