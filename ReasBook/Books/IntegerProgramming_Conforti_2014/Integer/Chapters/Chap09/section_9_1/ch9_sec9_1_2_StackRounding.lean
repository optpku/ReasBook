/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackLoop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackVertices
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackBack

/-! Refine the rounding computation while retaining its certificate,
candidate count and domain test. The factor three applies to the combined
instruction subtotal, independently of the number of rows. -/
namespace FlatnessBits.StackRounding
open RationalGrid RoundingSearch FrameRounding Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open FrameDet
open scoped Matrix

def prepare : Option (Data n × (Matrix (Fin m) (Fin n) ℚ × (Fin m → ℚ)) × ℕ) := do
  let (xs, t) ← StackVertices.run A b
  let u ← xs.head?
  let (z, r) ← StackFrames.choose u xs
  let (B, w) ← StackFrames.build u z
  let ((U, v), l) ← StackFrames.transform A b B u
  return ((B, u), (U, v), t + r + w + l)

/-- Separate the initial vertex, selection, frame and affine charges.
All four terms come from the programs used by prepare. -/
theorem prepare_exact {u : Point n} (hu : (VertexList.points A b).head? = some u) :
    let xs := VertexList.points A b
    let l := StackFrames.ledger u (fun _ ↦ u) (RationalGrid.vectors xs n)
    let B := matrix u l.1
    prepare A b = some ((B, u), (A * B, b - A *ᵥ u),
      StackVertices.cost A b + l.2 + StackFrames.matrixCost u l.1 +
        StackFrames.transformCost A b B u) := by
  simp only [prepare, StackVertices.execution, hu, StackFrames.choose, StackFrames.recorded,
    StackFrames.matrix_exact, StackFrames.transform_exact, Option.bind_eq_bind, Option.bind_some]
  rfl

def search : Option (Data n × Data n × ℕ × ℕ) := do
  let ((B, u), (U, v), t) ← prepare A b
  let (ans, s) := StackLoop.search U v
  let (p, c) ← ans
  return ((B, u), p, c, t + s)

def solve : Option (Bits × ℕ × ℕ) := do
  let ((B, u), (D, a), c, t) ← search A b
  let (W, r) ← StackInverse.run B
  let (y, s) ← StackBack.back B W u D a
  return (y, c, t+r+s)

def run (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let (a, u) ← CanonicalInput.decode xs
  let (ok, t) ← ReducedDomain.check a.A a.b
  if !ok then return (none, u+t)
  let (y, c, r) ← solve a.A a.b
  return (some (y, c), u+t+r)

theorem same_search {f p : Data n} {c t : ℕ}
    (h : NormalizedSearch.run A b = some (f, p, c, t)) :
    ∃ s, search A b = some (f, p, c, s) ∧ t ≤ s ∧ s ≤ 3*t := by
  obtain ⟨_, lo, hi⟩ := StackVertices.accounting A b
  simp only [NormalizedSearch.run, ReducedVertices.execution, Option.bind_eq_bind, Option.bind_some] at h
  simp only [search, prepare, StackVertices.execution, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, r⟩, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨B, w⟩, hB, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨U, v⟩, l⟩, hU, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨q, d⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨r', hz', lr, hr⟩ := StackFrames.choice hz
  rw [ReducedFrameMatrix.execution] at hB
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hB)
  rw [ReducedAffineSystem.execution] at hU
  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Option.some.inj hU)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  obtain ⟨w', hB', lw, hw⟩ := StackFrames.built u z
  obtain ⟨l', hU', ll, hl⟩ := StackFrames.transformed A b (FrameDet.matrix u z) u
  obtain ⟨hg, lg, ug⟩ := StackLoop.same (A * FrameDet.matrix u z) (b - A *ᵥ u)
  simp only [hu, hz', hB', hU', hg, hq, Option.bind_some, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq]
  exact ⟨_, ⟨trivial, trivial, trivial, rfl⟩, by omega, by omega⟩

theorem same_solve {y : Bits} {c t : ℕ}
    (h : NormalizedRounding.solve A b = some (y, c, t)) :
    ∃ s, solve A b = some (y, c, s) ∧ t ≤ s ∧ s ≤ 3*t := by
  simp only [NormalizedRounding.solve, Option.bind_eq_bind] at h
  obtain ⟨⟨⟨B, u⟩, ⟨D, a⟩, j, l⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨W, r⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ys, v⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, he, lo, hi⟩ := same_search A b hs
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨r', hw', lr, ur⟩ := StackInverse.same B hw
  obtain ⟨v', hv', lv, uv⟩ := StackBack.same B W u D a hv
  exact ⟨s+r'+v', by simp [solve, he, hw', hv'], by omega, by omega⟩

theorem same {xs : Bits} {ans : Option (Bits × ℕ)} {t : ℕ}
    (h : NormalizedRounding.run xs = some (ans, t)) :
    ∃ s, run xs = some (ans, s) ∧ t ≤ s ∧ s ≤ 3*t := by
  simp only [NormalizedRounding.run, Option.bind_eq_bind] at h
  obtain ⟨⟨a, u⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ok, l⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
  cases ok with
  | false =>
    simp only [Bool.not_false, if_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨u+l, by simp [run, ha, ho], le_rfl, by omega⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Option.pure_def, Option.bind_some] at h
    obtain ⟨⟨y, c, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hs, lo, hi⟩ := same_solve a.A a.b hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨u+l+s, by simp [run, ha, ho, hs], by omega, by omega⟩

theorem textbook (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, run (system U v) = some (ans, t) ∧
      t + ans.elim 0 (fun z ↦ z.1.length) ≤ p.eval (rational_linear_system_encoding_size U v) ∧
      match ans with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
          IsCompact (rational_matrix_polyhedron U v))
      | some (y, c) => Valid U v y ∧ c ≤ k := by
  obtain ⟨p, k, hp⟩ := NormalizedRounding.textbook d
  refine ⟨3*p, k, ?_⟩
  intro r U v
  obtain ⟨ans, t, ht, hb, hs⟩ := hp U v
  obtain ⟨s, he, _, hi⟩ := same ht
  refine ⟨ans, s, he, ?_, hs⟩
  rw [eval_mul, eval_ofNat]
  omega

end FlatnessBits.StackRounding
