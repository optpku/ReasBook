/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AttachedFrontier

/-! A directional step of Exercise 9.10. The given direction must still
be obtained by the geometric step. Once supplied, a step returns a point
in the original coordinates or a list of strictly smaller positive-dimensional
residuals with exactly the same union of lifted integer points. -/
namespace FlatnessBits.BranchStep
open Polynomial LiftPath BranchSearch
open FrontierFinish (amount region)
variable {k : ℕ}

inductive Result (k : ℕ) where
  | found (z : Fin k → ℤ)
  | next (rs : List (Residual k))

def payload : Result k → ℕ
  | .found z => EncodingSize.integerVector z
  | .next rs => amount rs + rs.length

def sound (r : Residual k) : Result k → Prop
  | .found z => z ∈ r.image
  | .next rs => region rs = r.image ∧
      ∀ v ∈ rs, v.ready ∧ 0 < v.s.n ∧ v.s.n < r.s.n

def expand : (s : SystemReader.Input) → LiftPath.Path s.n k → (Fin s.n → ℤ) →
    Option (List (Residual k) × ℕ)
  | ⟨_, 0, _, _⟩, _, _ => none
  | ⟨_, _ + 1, A, b⟩, path, d => AttachedFrontier.run A b path d

def run (r : Residual k) (d : Fin r.s.n → ℤ) : Option (Result k × ℕ) := do
  let (rs, t) ← expand r.s r.path d
  let (z, u) ← FrontierFinish.run rs
  return ((match z with | some x => .found x | none => .next rs), t + u)

def input (r : Residual k) (d : Fin r.s.n → ℤ) := r.costSize + EncodingSize.integerVector d

theorem expansion (h : ℕ) : ∃ p : Polynomial ℕ, ∀ {k : ℕ} (r : Residual k),
    IsCompact (rational_matrix_polyhedron r.s.A r.s.b) → 0 < r.s.n → r.s.n ≤ h →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ∃ rs t, expand r.s r.path d.1 = some (rs, t) ∧
      (∀ v ∈ rs, v.ready ∧ v.s.n < r.s.n) ∧ region rs = r.image ∧
      t + amount rs + rs.length ≤ p.eval (input r d.1) := by
  induction h with
  | zero =>
    refine ⟨0, ?_⟩
    intro k r _ ha hb
    omega
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := AttachedFrontier.certified n
    refine ⟨p + q, ?_⟩
    intro k r hr hn hb d
    rw [eval_add]
    by_cases ht : r.s.n ≤ n
    · obtain ⟨rs, t, he, hv, hj, hw⟩ := hp r hr hn ht d
      exact ⟨rs, t, he, hv, hj, hw.trans (Nat.le_add_right _ _)⟩
    obtain ⟨⟨m, j, A, b⟩, el, path⟩ := r
    have e : j = n + 1 := by change j ≤ n + 1 at hb; change ¬j ≤ n at ht; omega
    subst j
    obtain ⟨rs, t, he, hv, hj, hw⟩ := hq A b path hr d
    refine ⟨rs, t, he, fun v hm ↦ ⟨(hv v hm).1, Nat.lt_succ_of_le (hv v hm).2⟩,
      hj, hw.trans (le_trans (evalMono q ?_) (Nat.le_add_left _ _))⟩
    simp only [AttachedFrontier.input, ProjectionPolynomial.size, input, Residual.costSize]
    omega

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k,
    IsCompact (rational_matrix_polyhedron r.s.A r.s.b) → 0 < r.s.n →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ∃ y t, run r d.1 = some (y, t) ∧ sound r y ∧
      t + payload y ≤ p.eval (input r d.1) := by
  obtain ⟨p, hp⟩ := expansion k
  obtain ⟨q, hq⟩ := FrontierFinish.certified k
  refine ⟨p + q.comp p, ?_⟩
  intro r hr hn d
  obtain ⟨rs, t, ht, hv, he, bt⟩ := hp r hr hn r.path.dimension d
  obtain ⟨z, u, hu, hz, bu⟩ := hq rs (fun v hm ↦ (hv v hm).1)
  have hw := bu.trans (evalMono q (show amount rs ≤ p.eval (input r d.1) by omega))
  rw [eval_add, eval_comp]
  cases z with
  | none =>
    refine ⟨.next rs, t + u, ?_, ⟨he, fun v hm ↦ ⟨(hv v hm).1, hz v hm, (hv v hm).2⟩⟩, ?_⟩
    · rw [run]; refine feed ht ?_; exact feed hu rfl
    · rw [payload]
      omega
  | some x =>
    refine ⟨.found x, t + u, ?_, ?_, ?_⟩
    · rw [run]; refine feed ht ?_; exact feed hu rfl
    · change x ∈ r.image
      rwa [← he]
    · change u + EncodingSize.integerVector x ≤ _ at hw
      rw [payload]
      omega

end FlatnessBits.BranchStep
