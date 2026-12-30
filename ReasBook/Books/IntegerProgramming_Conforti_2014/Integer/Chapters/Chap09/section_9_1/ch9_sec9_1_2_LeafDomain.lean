/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DomainTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Leaf

/-! In dimension zero the underlying space is a singleton. A nonempty
system has nonempty interior and is compact. The leaf machine emits a
contradiction flag, so reading its false tag yields a positive answer. -/
namespace FlatnessBits.LeafDomain

def run (xs : Bits) : Option (Bool × ℕ) :=
  match FlatnessBits.run Leaf.code xs (xs.length + 4) with
  | some ([tag],t) => some (!tag,t)
  | _ => none

variable {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℚ) (b : Fin m → ℚ)

theorem check_iff : DomainTest.check A b = true ↔ ∀ i, 0 ≤ b i := by
  rw [DomainTest.check_iff]
  have mem (x : Fin 0 → ℝ) : x ∈ rational_matrix_polyhedron A b ↔ ∀ i, 0 ≤ b i := by
    rw [mem_rational_matrix_polyhedron]
    simp [Pi.le_def]
  constructor
  · rintro ⟨⟨x,hx⟩,_⟩
    exact (mem x).mp (interior_subset hx)
  · intro h
    have hu : rational_matrix_polyhedron A b = Set.univ :=
      Set.eq_univ_of_forall (fun x ↦ (mem x).mpr h)
    rw [hu,interior_univ]
    exact ⟨Set.univ_nonempty,isCompact_univ⟩

theorem certified :
    ∃ t, run (system A b) = some (DomainTest.check A b,t) ∧
      t ≤ 5 * rational_linear_system_encoding_size A b + 6 := by
  obtain ⟨tag,t,ht,he,_,hu⟩ := Leaf.execution A b
  refine ⟨t,?_,hu⟩
  have eq : (!tag) = DomainTest.check A b := by
    apply Bool.eq_iff_iff.mpr
    rw [check_iff A b,← ht]
    cases tag <;> decide
  rw [run,he]
  exact congrArg (fun x ↦ some (x,t)) eq

end FlatnessBits.LeafDomain
