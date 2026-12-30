/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Explicit.Packet

/-! A lower check on what the outer bill actually covers, and a uniform
bound for the serialized program with the original correctness predicate. -/
namespace Explicit722
open EllipsoidCut EllipsoidCut.Grid
variable {m n : ℕ}

lemma build_covers (cells src dst : ℕ) : cells + src + dst ≤ build cells src dst := by
  unfold build
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold transfer; positivity))
  omega

lemma invoke_covers (m n bits work : ℕ) : bits + work + 1 ≤ invoke m n bits work := by
  unfold invoke
  dsimp only
  refine le_trans ?_ (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ (by unfold transfer; positivity)) work)
  omega

/-- Includes both passes over the source frame, every destination slot and
both passes over the new frame, as well as the actual callback and reply.
This bound is additional to the uniform upper bound. -/
def traffic (c : Config) (u : Rows m n) :=
  let a := u.encode.length
  let p := scale c.a c.e (n + length u.A u.b)
  let rows := u.extend p.1
  let t := rows.encode.length
  let r := decideSystem c.K c.d rows.A rows.b
  (m*(n+1)+a+a) + p.2 + (p.1+3) +
    ((n+n+m)*(n+1) + (a+(p.1+3)) + t) + (t+r.2+1) + (packet (freeze r.1)).length

theorem accounting (c : Config) (u : Rows m n) :
    traffic c u ≤ (execute c u).charges.total := by
  have hi (a : ℕ) : m*(n+1)+a+a ≤ unpack m n a :=
    (build_covers _ _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hh (H : ℕ) : H+3 ≤ shift H := Nat.le_mul_of_pos_right _ (by positivity)
  have he (w : ℕ) : w ≤ emit n w := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold transfer; positivity))
    omega
  simp only [traffic,execute,Rows.count_encode,Charges.total]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (hi _) le_rfl) (hh _))
    (build_covers _ _ _)) (invoke_covers _ _ _ _)) (he _)

theorem uniform_packet :
    ∃ c : Config, ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (u : Rows m n),
      let r := execute c u
      (interpret (decode n r.message)).IsCorrect u.A u.b ∧
      traffic c u ≤ r.charges.total ∧ r.charges.total ≤ p.eval (n + length u.A u.b) := by
  obtain ⟨c,p,h⟩ := stored
  refine ⟨c,p,?_⟩
  intro m n u
  dsimp only
  rw [execute_decode]
  exact ⟨(h u).1,accounting c u,(h u).2.2.2⟩

/-- A nonempty singleton permits the negative tag. -/
theorem not_infeasibility :
    let A : Matrix (Fin 2) (Fin 1) ℚ := !![1;-1]
    let b : Fin 2 → ℚ := 0
    (rational_matrix_polyhedron A b).Nonempty ∧ (interpret none).IsCorrect A b := by
  intro A b
  have e : rational_matrix_polyhedron A b = {0} := by
    ext x
    rw [mem_rational_matrix_polyhedron,Set.mem_singleton_iff,funext_iff]
    change (∀ i, (A.map (Rat.castHom ℝ)) i ⬝ᵥ x ≤ (b i:ℝ)) ↔ _
    simp [A,b,Fin.forall_fin_two,Fin.forall_fin_one,dotProduct]
    constructor
    · intro h
      linarith
    · intro h
      simp [h]
  change _ ∧ interior (rational_matrix_polyhedron A b) = ∅
  rw [e]
  exact ⟨Set.singleton_nonempty _,interior_singleton _⟩

end Explicit722
