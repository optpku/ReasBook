/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerEntry

namespace FlatnessBits.LayerSearch
open SystemReader Polynomial

def solve := @TransferLoop.solve LayerFeed.driver

theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w q,
    solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode z,w) ∧
    FrameEntry.solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode z,q) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w ≤ 5*PlainDriver.amp k q+2 ∧
    w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  exact @TransferLoop.certified LayerFeed.driver k

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem outputs (bs : Bits) :
    let h : MarkerHeader.Encoded n (system A b) := ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩
    (∃ w, solve n (system A b) h = some (bs,w)) ↔
      ∃ t, PlainSearch.solve n (system A b) h = some (bs,t) := by
  obtain ⟨_,hf⟩ := certified n
  obtain ⟨_,hg⟩ := PlainSearch.certified n
  obtain ⟨z,w,q,he,hq,_⟩ := hf A b
  obtain ⟨a,t,v,ha,hv,_⟩ := hg A b
  have e := (Prod.mk.inj (Option.some.inj (hq.symm.trans hv))).1
  dsimp only
  rw [he,ha,e]
  simp

theorem negative_iff :
    (∃ w, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some ([true],w)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) :=
  (outputs A b _).trans (PlainSearch.negative_iff A b)

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some (false :: vector z,t) := by
  simp only [outputs]
  exact PlainSearch.witness A b hf

end FlatnessBits.LayerSearch
