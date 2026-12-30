/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedBatch

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
open BallSpace BallGain BallBox Columns FlatnessSupport
open Polynomial AxisCost
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Column indices for the triangular variables and the center. -/
def keys (n : ℕ) : List (Index n) :=
  (List.finRange n).flatMap fun i =>
    (none :: (List.finRange n).map some).map fun j => (i,j)

theorem keys_cover (i : Index n) : i ∈ keys n := by
  obtain ⟨i,_|j⟩ := i <;> simp [keys]

theorem keys_length (n : ℕ) : (keys n).length = dim n := by
  simp [keys,dim,List.length_flatMap,List.map_const',List.sum_replicate]

def entries (T : State (Index n)) : List ℚ :=
  (keys n).flatMap fun i => T.2 i :: (keys n).map (T.1 i)

theorem entries_length (T : State (Index n)) : (entries T).length = dim n * (dim n + 1) := by
  simp [entries,List.length_flatMap,keys_length,List.map_const',List.sum_replicate]

theorem entries_trim (p : ℕ) (T : State (Index n)) :
    (entries T).map (down p) = entries (trim p T) := by
  simp [entries,List.map_flatMap,trim,Function.comp_def]
  rfl

open AxisCost
attribute [local irreducible] machine

/-- All matrix and center entries after a single update. The bound includes
the unary precision on every call. It is in terms of the *unrounded* input
table to this stage, and excludes computing that table. -/
theorem step_charge : ∃ f : Polynomial ℕ, ∀ {d : ℕ} (b : ℕ) (S : State (Index d))
    (u : Space d ℚ),
    let p := places (dim d) b
    let xs := entries (Central.advance S u)
    ∃ rs, applyAll p xs = some rs ∧ List.Forall₂ (Charged p) xs rs ∧
      rs.map Prod.fst = (entries (step b S u)).map rational ∧
      (xs.map (fun q => (tape p q).length)).sum + (rs.map Prod.snd).sum ≤
        dim d * (dim d + 1) * f.eval (p + (xs.map EncodingSize.rational).sum) := by
  obtain ⟨f,hf⟩ := batch
  refine ⟨f,?_⟩
  intro d b S u p xs
  obtain ⟨rs,hr,ht,he,hb⟩ := hf p xs
  refine ⟨rs,hr,ht,?_,?_⟩
  · rw [he,step,dimension,← entries_trim,List.map_map]
    rfl
  · rwa [show xs.length = dim d * (dim d + 1) from entries_length _] at hb

end FlatnessBits.Rounded
