/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedDescent

/-! Exercise 9.10. Eliminate fixed rows until a contradiction, a feasible
leaf, or a full-dimensional compact system with certified rounding.
For compact input preserve the entire integer point set, not just existence.
The budget is for executed routines plus the retained payload. -/
namespace FlatnessBits.CompactDescent
open LiftPath FixedDescent Polynomial
variable {m n : ℕ}

def leaf : Runner m 0 := fun A b xs ↦ do
  let (ok, t) ← LeafDomain.run xs
  return (if ok then some ⟨⟨m, 0, A, b⟩, none, .stop⟩ else none, t)

def after (child : Runner m n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (xs : Bits) (k : WordCases.Case m) (t : ℕ) : Option (Answer (n + 1) × ℕ) := do
  match k with
  | .empty => return (none, t)
  | .unbounded => none
  | .full =>
    let (y, _, u) ← NormalizedRounding.solve A b
    return (some ⟨⟨m, n + 1, A, b⟩, some y, .stop⟩, t + u)
  | .fixed i =>
    let (a, u) ← descend child A b i xs
    return (a, t + u)

def advance (child : Runner m n) : Runner m (n + 1) := fun A b xs ↦ do
  let (k, t) ← RowClassification.inspect A b xs
  after child A b xs k t

def run {m : ℕ} : {n : ℕ} → Runner m n
  | 0 => leaf
  | _ + 1 => advance run

theorem empty (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h : rational_matrix_polyhedron A b = ∅) : Valid A b none := by
  intro he
  obtain ⟨z, hz⟩ := contains_integral_point_iff.mp he
  rw [h] at hz
  exact hz.elim

theorem terminal (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h : DetailedInput.valid A b .full) (y : Option Bits)
    (hy : match y with | none => n = 0 | some w => FrameRounding.Valid A b w) :
    Valid A b (some ⟨⟨m, n, A, b⟩, y, .stop⟩) := by
  refine ⟨⟨h.1, h.2, hy⟩, ?_⟩
  change BranchSearch.points A b = id '' BranchSearch.points A b
  rw [Set.image_id]

theorem leaf_correct : Correct (leaf (m := m)) (5*X + 6 + X) := by
  intro A b _
  obtain ⟨t, ht, hb⟩ := LeafDomain.certified A b
  have h := DetailedInput.leaf A b
  rw [eval_add, eval_add, eval_mul, eval_ofNat, eval_X, eval_ofNat]
  cases e : DomainTest.check A b <;> rw [e] at ht h
  · exact ⟨none, t, by simp [leaf, ht], empty A b h, hb.trans (Nat.le_add_right _ _)⟩
  · refine ⟨_, t, by simp only [leaf, ht, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, if_true], terminal A b h none rfl, ?_⟩
    change t + (0 + (rational_linear_system_encoding_size A b + 0)) ≤ _
    omega

private theorem eqBudget {t u z a b : ℕ} (r x : ℕ) (ht : t ≤ a) (hu : u + z ≤ b) :
    t + u + (0 + (x + z)) ≤ a + r + b + x := by omega

private theorem layerBudget {t u z a b : ℕ} (s x : ℕ) (ht : t ≤ a) (hu : u + z ≤ b) :
    t + u + z ≤ a + b + s + x := by omega

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem successor (n : ℕ) (p : Polynomial ℕ) : ∃ q : Polynomial ℕ,
    ∀ {m : ℕ} (child : Runner m n), Correct child p → Correct (advance child) q := by
  obtain ⟨q, hq⟩ := RowClassification.detailed n
  obtain ⟨r, hr⟩ := FixedDescent.bounded n p
  obtain ⟨s, _, hs⟩ := CaseRounding.solve_bound (n+1)
  refine ⟨q + r + s + X, ?_⟩
  intro m child ih A b hc
  obtain ⟨k, t, ht, hb, hk⟩ := hq A b
  rw [eval_add, eval_add, eval_add, eval_X]
  cases k with
  | empty =>
    refine ⟨none, t, by rw [advance]; refine feed ht ?_; rfl, empty A b hk, ?_⟩
    rw [show size (none : Answer (n+1)) = 0 from rfl]
    exact hb.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  | unbounded => exact (hk.2 hc.isBounded).elim
  | full =>
    obtain ⟨y, c, u, hu, hv, hy, _⟩ := hs A b hk
    refine ⟨some ⟨⟨m, n+1, A, b⟩, some y, .stop⟩, t+u, ?_, terminal A b hk (some y) hy, ?_⟩
    · rw [advance]; refine feed ht ?_; refine feed hu ?_; rfl
    · change t + u + (0 + (rational_linear_system_encoding_size A b + y.length)) ≤ _
      exact eqBudget _ _ hb hv
  | fixed i =>
    obtain ⟨a, u, hu, ha, hw⟩ := hr child ih A b hc i hk.2.2.1
    refine ⟨a, t+u, ?_, ha, layerBudget _ _ hb hw⟩
    rw [advance]
    refine feed ht ?_
    refine feed hu ?_
    rfl

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ},
    Correct (run (m := m) (n := n)) p := by
  induction n with
  | zero =>
    refine ⟨5*X + 6 + X, ?_⟩
    intro m
    rw [run]
    exact leaf_correct
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := successor n p
    refine ⟨q, ?_⟩
    intro m
    rw [run]
    exact hq _ hp

end FlatnessBits.CompactDescent
