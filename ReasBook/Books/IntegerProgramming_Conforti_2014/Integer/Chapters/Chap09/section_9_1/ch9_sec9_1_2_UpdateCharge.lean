/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateTables

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)
open BallSpace BallGain BallBox Columns FlatnessSupport Polynomial
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Binary AxisCost
attribute [local irreducible] Rounded.machine BallObjective.oracle

/-- One run of the fixed scalar rounding program for every entry of every
pre-rounding table. This includes the last update, even if its state is unused. -/
def calls := applyAll (digits A b) (rawList A b)

def accounted (rs : List (Bits × ℕ)) :=
  calls A b = some rs ∧ List.Forall₂ (Charged (digits A b)) (rawList A b) rs ∧
  rs.map Prod.fst = (roundedList A b).map rational

def expense (rs : List (Bits × ℕ)) :=
  ((rawList A b).map (fun q => (tape (digits A b) q).length)).sum + (rs.map Prod.snd).sum

theorem rounds_uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ rs, accounted U v rs ∧ expense U v rs ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := sum_uniform
  obtain ⟨f,hf⟩ := batch
  refine ⟨entriesPoly * f.comp p,?_⟩
  intro r d U v hc
  obtain ⟨rs,hr,ht,he,hb⟩ := hf (digits U v) (rawList U v)
  refine ⟨rs,⟨hr,ht,?_⟩,hb.trans ?_⟩
  · rw [← rounded_entries,List.map_map]
    exact he
  · rw [eval_mul,eval_comp]
    exact Nat.mul_le_mul (entry_count U v hc) (evalMono _ (hp U v hc))

/-- Combined actual traces for plane queries and all dyadic truncations.
Arithmetic that generates the raw tables and the outer loops is excluded. -/
theorem combined : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    let xs := points U v (inputBits U v)
    FrameRounding.Valid U v (Rounded.compute U v) ∧
    ∃ planes rs, replay U v xs = some planes ∧ List.Forall₂ (Bill U v) xs planes ∧
      accounted U v rs ∧
      ((xs.map fun z => (input U v z).length).sum + (planes.map Prod.snd).sum) +
        expense U v rs ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := replay_uniform
  obtain ⟨q,hq⟩ := rounds_uniform
  refine ⟨p + q,?_⟩
  intro r d U v hi hc xs
  obtain ⟨hw,planes,he,hf,_,hb⟩ := hp U v hi hc
  obtain ⟨rs,hr,ht⟩ := hq U v hc
  exact ⟨hw,planes,rs,he,hf,hr,by rw [eval_add]; exact Nat.add_le_add hb ht⟩

end FlatnessBits.UpdateSize
