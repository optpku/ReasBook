/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Selector
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Compatibility

/-! Exercise 9.10, full-dimensional calls. Evaluate a finite list of
monomials for the fuel budget and decode the actual result of the two
machines. The trace concerns these calls only, not the surrounding search. -/
namespace FlatnessBits.BranchSearch
open LegacyPolytope
variable {m n : ℕ}

abbrev Terms := List (ℕ × ℕ)
def fuel (p : Terms) (x : ℕ) := (p.map fun t ↦ t.1 * x ^ t.2).sum

theorem terms_exist (p : Polynomial ℕ) : ∃ ts : Terms, ∀ x, fuel ts x = p.eval x := by
  induction p using Polynomial.induction_on' with
  | monomial k a => exact ⟨[(a,k)], fun x ↦ by simp [fuel, Polynomial.eval_monomial]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a ++ b, fun x ↦ ?_⟩
    rw [Polynomial.eval_add, ← ha, ← hb]
    simp [fuel]

variable (s : Pipeline) (ts : Terms)

def readResult (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) := do
  let x := system A b
  let (out, cost) ← s.runPair x (fuel ts x.length)
  let result ← decode n out
  return (result, cost)

theorem readResult_spec (ht : ∀ x, fuel ts x = s.bound.eval x)
    (hp : PolytopeCorrect s n) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ (c : Cert (rational_matrix_polyhedron A b)), ∃ y a e,
      readResult s ts A b = some (c.map (fun z ↦ z.1) (fun d ↦ d.1), a + e) ∧
      run s.first.code (system A b) (fuel ts (system A b).length) = some (y, a) ∧
      run s.second.code y (fuel ts (system A b).length - a) = some (encodeCertificate c, e) ∧
      (encodeCertificate c).length < e ∧ a + e ≤ fuel ts (system A b).length := by
  obtain ⟨c,cost,h⟩ := hp A b hi hc
  rw [← ht] at h
  obtain ⟨y,a,e,h₁,h₂,rfl,_,h₃,h₄⟩ := Pipeline.trace h
  refine ⟨c,y,a,e,?_,h₁,h₂,h₃,h₄⟩
  simp [readResult,h,decode_encode]

/-- The zero direction marks a failed or ill-formed run. The correctness
proof below rules this case out on every call made by the strategy. -/
def full : FullStep := fun A b ↦
  match readResult s ts A b with
  | none => .inr 0
  | some (result, _) => result

theorem full_spec (ht : ∀ x, fuel ts x = s.bound.eval x) (hp : ∀ n, PolytopeCorrect s n) :
    FullSpec (full s ts) := by
  intro m n A b hi hc
  obtain ⟨c,y,a,e,h,_⟩ := readResult_spec s ts ht (hp _) A b hi hc
  cases c with
  | inl z => simp only [full,h]; exact z.2
  | inr d => simp only [full,h]; exact d.2

def runSearch (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  BoxReduction.solve A b (plan (full s ts))

theorem search_spec_of_pipeline (ht : ∀ x, fuel ts x = s.bound.eval x)
    (hp : ∀ n, PolytopeCorrect s n) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (∀ z, runSearch s ts A b = some z → Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
    (runSearch s ts A b = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) :=
  all_inputs (full_spec s ts ht hp) A b

end FlatnessBits.BranchSearch

namespace FlatnessBits.BranchSearch
open LegacyPolytope

/-- A single budget for all actual full-dimensional calls, measured in
the chapter's encoding. No parameter of the budget depends on row count,
dimension, or certificate. This accounts only for the two machine phases. -/
theorem decoded_cost (s : Pipeline) (ts : Terms) (ht : ∀ x, fuel ts x = s.bound.eval x)
    (hp : ∀ n, PolytopeCorrect s n) :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interior (rational_matrix_polyhedron A b)).Nonempty →
      IsCompact (rational_matrix_polyhedron A b) →
      ∃ (c : Cert (rational_matrix_polyhedron A b)), ∃ cost,
        readResult s ts A b = some (c.map (fun z ↦ z.val) (fun d ↦ d.val), cost) ∧
        (encodeCertificate c).length < cost ∧
        cost ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,h⟩ := s.uniform_textbook_cost
  refine ⟨p,?_⟩
  intro m n A b hi hc
  obtain ⟨c,hc'⟩ := hp n A b hi hc
  obtain ⟨cost,hr,hz,hcost⟩ := h A b hc _ hc'
  refine ⟨c,cost,?_,hz,hcost⟩
  simp [readResult,ht,hr,decode_encode]

/-- Reduction from the full-dimensional pipeline contract to search
correctness on arbitrary systems, with a finite budget description. -/
theorem pipeline_reduction (s : Pipeline) (hp : ∀ n, PolytopeCorrect s n) :
    ∃ ts : Terms, (∀ x, fuel ts x = s.bound.eval x) ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        (∀ z, runSearch s ts A b = some z → Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
        (runSearch s ts A b = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  obtain ⟨ts,ht⟩ := terms_exist s.bound
  exact ⟨ts,ht,fun _ _ ↦ search_spec_of_pipeline s ts ht hp _ _⟩

end FlatnessBits.BranchSearch
