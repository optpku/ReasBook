/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectedFrontier
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathJoin

/-! Expand a residual and attach its preceding substitutions to each child.
Count their stored sizes, including repeated occurrences of the old path.
Path concatenation and list operations still run on the host. -/
namespace FlatnessBits.AttachedFrontier
open Polynomial LiftPath BranchSearch
open FrontierFinish (amount region)
variable {m n k : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
  (path : LiftPath.Path (n + 1) k)

def run (d : Fin (n + 1) → ℤ) : Option (List (Residual k) × ℕ) := do
  let (rs, t) ← ProjectedFrontier.run A b d
  return (rs.map (PathJoin.attach path), t)

def input (d : Fin (n + 1) → ℤ) := ProjectionPolynomial.size A b d + path.size

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m k : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ)
    (p₀ : LiftPath.Path (n + 1) k),
    IsCompact (rational_matrix_polyhedron U v) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron U v),
    ∃ rs t, run U v p₀ d.1 = some (rs, t) ∧
      (∀ r ∈ rs, r.ready ∧ r.s.n ≤ n) ∧
      region rs = p₀.apply '' points U v ∧
      t + amount rs + rs.length ≤ p.eval (input U v p₀ d.1) := by
  obtain ⟨p, hp⟩ := ProjectedFrontier.certified n
  refine ⟨p + p * X, ?_⟩
  intro m k U v p₀ hc d
  obtain ⟨rs, t, ht, hr, he, hb⟩ := hp U v hc d
  refine ⟨rs.map (PathJoin.attach p₀), t, ?_, ?_, ?_, ?_⟩
  · rw [run, ht]
    rfl
  · intro z hz
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hz
    exact hr r hr'
  · rw [PathJoin.region, he]
  · rw [PathJoin.amount, List.length_map, eval_add, eval_mul, eval_X]
    have hs : ProjectionPolynomial.size U v d.1 ≤ input U v p₀ d.1 := Nat.le_add_right _ _
    have hb' := hb.trans (evalMono p hs)
    have ht' := Nat.mul_le_mul ((Nat.le_add_left _ _).trans hb')
      (show p₀.size ≤ input U v p₀ d.1 from Nat.le_add_left _ _)
    omega

end FlatnessBits.AttachedFrontier
