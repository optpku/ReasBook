/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateReplay

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)
open BallSpace BallGain BallBox Columns FlatnessSupport Polynomial
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Binary AxisCost
attribute [local irreducible] UpdateCode.program Rounded.machine BallObjective.oracle

def rawAccount (rs : List (Bits × ℕ)) :=
  rawCalls A b (trajectory A b) = some rs ∧ List.Forall₂ (RawTrace A b) (trajectory A b) rs ∧
    rs.map Prod.fst = (trajectory A b).map (rawOutput A b)

def rawExpense (rs : List (Bits × ℕ)) :=
  ((trajectory A b).map (fun S => (rawInput A b S).length)).sum + (rs.map Prod.snd).sum

theorem raw_uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ rs, rawAccount U v rs ∧ rawExpense U v rs ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨f,hf⟩ := normal_uniform
  obtain ⟨p,hp⟩ := UpdateCode.measured
  refine ⟨queryPolynomial * p.comp (widthPoly + f),?_⟩
  intro r d U v hc
  rw [eval_mul, eval_comp, eval_add]
  obtain ⟨hk,ht⟩ := trajectory_size U v hc
  let l := rational_linear_system_encoding_size U v
  suffices h : ∀ S ∈ trajectory U v,
      ∃ t, Trace UpdateCode.program (rawInput U v S) (rawOutput U v S) t ∧
        (rawInput U v S).length + t ≤ p.eval (widthPoly.eval l + f.eval l) by
    obtain ⟨rs,hr,hc',ho,hb⟩ := raw_batch U v _ _ h
    exact ⟨rs,⟨hr,hc',ho⟩,hb.trans (Nat.mul_le_mul_right _ (trajectory_length U v hc))⟩
  intro S hs
  have hm : S.2 ∈ points U v (inputBits U v) := by
    rw [← trajectory_centers]
    exact List.mem_map_of_mem hs
  apply hp (numbering d) S (normalAt U v S.2)
    ((Nat.le_add_right _ _).trans (hk.trans (Nat.le_add_right _ _)))
    (enlarge (ht S hs) (Nat.le_add_right _ _))
  intro i
  exact (to_height _).trans ((hf U v hc S.2 hm i).trans (Nat.le_add_left _ _))

/-- Three families of bit calls along the same trajectory. This does not price
the driver, changes of representation, or final selection. -/
theorem all_calls : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    let xs := points U v (inputBits U v)
    FrameRounding.Valid U v (Rounded.compute U v) ∧
    ∃ planes rs ts, replay U v xs = some planes ∧ List.Forall₂ (Bill U v) xs planes ∧
      accounted U v rs ∧ rawAccount U v ts ∧
      ((xs.map fun z => (input U v z).length).sum + (planes.map Prod.snd).sum) +
        expense U v rs + rawExpense U v ts ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := combined
  obtain ⟨q,hq⟩ := raw_uniform
  refine ⟨p + q,?_⟩
  intro r d U v hi hc xs
  obtain ⟨hw,planes,rs,he,hf,hr,hb⟩ := hp U v hi hc
  obtain ⟨ts,ht,hg⟩ := hq U v hc
  exact ⟨hw,planes,rs,ts,he,hf,hr,ht,by rw [eval_add]; exact Nat.add_le_add hb hg⟩

end FlatnessBits.UpdateSize
