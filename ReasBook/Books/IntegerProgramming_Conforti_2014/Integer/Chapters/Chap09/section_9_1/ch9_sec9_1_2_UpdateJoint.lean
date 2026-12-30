/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateFused

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)
open BallSpace BallGain BallBox Columns FlatnessSupport Polynomial
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Binary AxisCost
attribute [local irreducible] UpdateCode.writeState Rounded.machine BallObjective.oracle

def fusedAccount (rs : List (Bits × ℕ)) :=
  fusedCalls A b (trajectory A b) = some rs ∧ List.Forall₂ (FusedTrace A b) (trajectory A b) rs ∧
    rs.map Prod.fst = (trajectory A b).map (fusedOutput A b)

def fusedExpense (rs : List (Bits × ℕ)) :=
  ((trajectory A b).map (fun S => (fusedInput A b S).length)).sum + (rs.map Prod.snd).sum

theorem fused_uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ rs, fusedAccount U v rs ∧ fusedExpense U v rs ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨f,hf⟩ := normal_uniform
  obtain ⟨p,hp⟩ := UpdateCode.step_cost
  refine ⟨queryPolynomial * p.comp (widthPoly + f),?_⟩
  intro r d U v hc
  rw [eval_mul, eval_comp, eval_add]
  obtain ⟨hk,ht⟩ := trajectory_size U v hc
  let l := rational_linear_system_encoding_size U v
  suffices h : ∀ S ∈ trajectory U v,
      ∃ t, Trace UpdateCode.writeState (fusedInput U v S) (fusedOutput U v S) t ∧
        (fusedInput U v S).length + t ≤ p.eval (widthPoly.eval l + f.eval l) by
    obtain ⟨rs,hr,hc',ho,hb⟩ := fused_batch U v _ _ h
    exact ⟨rs,⟨hr,hc',ho⟩,hb.trans (Nat.mul_le_mul_right _ (trajectory_length U v hc))⟩
  intro S hs
  have hm : S.2 ∈ points U v (inputBits U v) := by
    rw [← trajectory_centers]
    exact List.mem_map_of_mem hs
  have hh := hp (l := widthPoly.eval l + f.eval l) (numbering d) S (normalAt U v S.2) (depth U v)
  rw [dimension] at hh
  apply hh (hk.trans (Nat.le_add_right _ _))
    (enlarge (ht S hs) (Nat.le_add_right _ _))
  intro i
  exact (to_height _).trans ((hf U v hc S.2 hm i).trans (Nat.le_add_left _ _))

/-- Counts plane queries and complete finite precision updates once each.
Repacking between calls, iteration control and final selection remain separate. -/
theorem fused_total : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    let xs := points U v (inputBits U v)
    FrameRounding.Valid U v (Rounded.compute U v) ∧
    ∃ planes rs, replay U v xs = some planes ∧ List.Forall₂ (Bill U v) xs planes ∧
      fusedAccount U v rs ∧
      ((xs.map fun z => (input U v z).length).sum + (planes.map Prod.snd).sum) +
        fusedExpense U v rs ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := replay_uniform
  obtain ⟨q,hq⟩ := fused_uniform
  refine ⟨p + q,?_⟩
  intro r d U v hi hc xs
  obtain ⟨hw,planes,he,hf,_,hb⟩ := hp U v hi hc
  obtain ⟨rs,hr,ht⟩ := hq U v hc
  exact ⟨hw,planes,rs,he,hf,hr,by rw [eval_add]; exact Nat.add_le_add hb ht⟩

end FlatnessBits.UpdateSize
