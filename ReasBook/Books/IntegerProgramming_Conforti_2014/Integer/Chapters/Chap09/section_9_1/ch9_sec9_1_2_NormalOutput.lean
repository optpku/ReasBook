/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformGrid

/-! The normalized search in each dimension takes its scaled output from
a single finite list, independently of the input rows and coefficients. -/
namespace FlatnessBits.NormalOutput
open RationalGrid RoundingSearch

theorem bounded (d : ℕ) : ∃ k : ℕ, ∀ {r : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ)
    (h : FrameBody.Normal (rational_matrix_polyhedron A b)),
    let p := ScaledInspect.scaled (generate A b (UniformGrid.full h) (UniformGrid.compact A b h))
    rational_linear_system_encoding_size p.1 p.2 ≤ k := by
  obtain ⟨k,hk⟩ := UniformGrid.levels d
  let size (x : Data d) := rational_linear_system_encoding_size
    (ScaledInspect.scaled x).1 (ScaledInspect.scaled x).2
  let xs := (List.range (k+1)).flatMap (grid d)
  refine ⟨(xs.map size).toFinset.sup id,?_⟩
  intro r A b h
  let hi := UniformGrid.full h
  let hc := UniformGrid.compact A b h
  have hm : generate A b hi hc ∈ grid d (level A b hi hc) :=
    List.mem_of_find?_eq_some (RoundingSearch.first A b hi hc).1
  have hx : generate A b hi hc ∈ xs :=
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (hk A b h)),hm⟩
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem hx))

end FlatnessBits.NormalOutput
