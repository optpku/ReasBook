/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackEval
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_NormalizedRounding

/-! Run the framed arithmetic throughout the choice of a maximal simplex
and its affine coordinate transformation. The determinant comparison
includes both candidates even on ties. -/
namespace FlatnessBits.StackFrames
open FrameDet FractionExpr
open scoped Matrix
variable {n m : ℕ}

def scan (u : Point n) (v : Frame n) : List (Frame n) → Option (Frame n × ℕ)
  | [] => some (v, 0)
  | w :: ws => do
    let (keep, t) ← StackEval.test (compareVol u v w)
    let (z, r) ← scan u (if keep then v else w) ws
    return (z, t + r)

def choose (u : Point n) (xs : List (Point n)) :=
  scan u (fun _ ↦ u) (RationalGrid.vectors xs n)

/-- Specification only. The active scan invokes the sign program on each
comparison. This records the charge along that very path. -/
def ledger (u : Point n) (v : Frame n) : List (Frame n) → Frame n × ℕ
  | [] => (v, 0)
  | w :: ws =>
    let e := compareVol u v w
    let (z, r) := ledger u (if 0 ≤ val e then v else w) ws
    (z, StackEval.steps e + r)

theorem recorded (u : Point n) (v : Frame n) (ws : List (Frame n)) :
    scan u v ws = some (ledger u v ws) := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih =>
    simp only [scan, StackEval.test_spec, Option.bind_eq_bind, Option.bind_some,
      decide_eq_true_eq, ih, ledger]
    rfl

theorem trace (u : Point n) (v : Frame n) (ws : List (Frame n)) :
    ∃ z t s, FramePick.scan u v ws = some (z, t) ∧ scan u v ws = some (z, s) ∧
      t ≤ s ∧ s ≤ 3 * t := by
  induction ws generalizing v with
  | nil => exact ⟨v, 0, 0, rfl, rfl, le_rfl, le_rfl⟩
  | cons w ws ih =>
    let e := compareVol u v w
    obtain ⟨he, hl, hh⟩ := StackEval.stages e
    obtain ⟨z, t, s, ht, hs, lo, hi⟩ :=
      ih (if decide (0 ≤ val e) then v else w)
    refine ⟨z, FractionEval.steps e + t, StackEval.steps e + s, ?_, ?_, by omega, by omega⟩
    · simp only [FramePick.scan, FractionEval.test_spec, Option.bind_eq_bind, Option.bind_some]
      rw [ht]
      rfl
    · rw [scan, he]
      simp only [Option.bind_eq_bind, Option.bind_some, hs]
      rfl

theorem choice {u : Point n} {xs : List (Point n)} {z : Frame n} {t : ℕ}
    (h : FramePick.run u xs = some (z, t)) :
    ∃ s, choose u xs = some (z, s) ∧ t ≤ s ∧ s ≤ 3 * t := by
  obtain ⟨v, a, s, ha, hs, hl, hh⟩ := trace u (fun _ ↦ u) (RationalGrid.vectors xs n)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans h))
  exact ⟨s, hs, hl, hh⟩

theorem fits_word (e : Expr) : ReducedValue.Good (StackEval.eval (weight e) e) := by
  rw [StackEval.execution e _ le_rfl]
  intro x y c h
  cases h
  exact ⟨weight e, num e, den e, rfl, rfl, fits e⟩

def scalar (e : Expr) :=
  ReducedValue.finish (StackEval.eval (weight e) e) (fits_word e)

def cost (e : Expr) :=
  StackEval.charge (weight e) e + WordRatio.charge (weight e) (num e) (den e)

theorem execution (e : Expr) : scalar e = some (val e, cost e) := by
  suffices ∀ h : ReducedValue.Good (StackEval.eval (weight e) e),
      ReducedValue.finish _ h = some (val e, cost e) from this (fits_word e)
  rw [StackEval.execution e _ le_rfl]
  intro h
  rw [ReducedValue.finish, WordRatio.execution _ _ _ (fits e).1 (fits e).2, value]
  rfl

def Compared (a b : ℕ) := a ≤ b ∧ b ≤ 3 * a

theorem scalar_cost (e : Expr) : Compared (ReducedValue.cost e) (cost e) := by
  have hw : 0 < weight e := by cases e <;> rw [weight] <;> omega
  have h := StackEval.comparison _ hw e
  unfold Compared cost ReducedValue.cost
  omega

theorem sum_cost {ι : Type} [Fintype ι] {a b : ι → ℕ} (h : ∀ i, Compared (a i) (b i)) :
    Compared (∑ i, a i) (∑ i, b i) := by
  constructor
  · exact Finset.sum_le_sum (fun i _ ↦ (h i).1)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ (h i).2)

open WordFrameMatrix in
def build (u : Point n) (z : Frame n) : Option (Columns.Shape n × ℕ) := do
  let (a, t) ← FractionValue.tabulate n fun i ↦
    FractionValue.tabulate n fun j ↦ scalar (entry u z i j)
  return (Matrix.of a, t)

open WordFrameMatrix in
def matrixCost (u : Point n) (z : Frame n) := ∑ i, ∑ j, cost (entry u z i j)

open WordFrameMatrix in
theorem matrix_exact (u : Point n) (z : Frame n) :
    build u z = some (matrix u z, matrixCost u z) := by
  have h := FractionValue.tabulate_spec n
    (fun i ↦ FractionValue.tabulate n fun j ↦ scalar (entry u z i j))
    (fun i j ↦ z j i - u i) (fun i ↦ ∑ j, cost (entry u z i j))
    (fun i ↦ FractionValue.tabulate_spec n _ _ _ (fun j ↦ execution (entry u z i j)))
  rw [build, h]
  rfl

open WordFrameMatrix in
theorem built (u : Point n) (z : Frame n) :
    ∃ t, build u z = some (matrix u z, t) ∧ Compared (ReducedFrameMatrix.cost u z) t :=
  ⟨_, matrix_exact u z, sum_cost (fun i ↦ sum_cost (fun j ↦ scalar_cost (entry u z i j)))⟩

open WordAffineSystem FractionRows Columns
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (B : Shape n) (u : Point n)

def transform : Option ((Matrix (Fin m) (Fin n) ℚ × (Fin m → ℚ)) × ℕ) := do
  let (M, t) ← FractionValue.tabulate m fun i ↦
    FractionValue.tabulate n fun j ↦ scalar (entry A B i j)
  let (v, s) ← FractionValue.tabulate m fun i ↦ scalar (slack A b u i)
  return ((Matrix.of M, v), t + s)

def transformCost :=
  (∑ i, ∑ j, cost (entry A B i j)) + ∑ i, cost (slack A b u i)

theorem transform_exact :
    transform A b B u = some ((A * B, b - A *ᵥ u), transformCost A b B u) := by
  have hr (i : Fin m) := FractionValue.tabulate_spec n
    (fun j ↦ scalar (entry A B i j)) ((A * B) i) (fun j ↦ cost (entry A B i j))
    (fun j ↦ by simp only [execution, entry_val])
  have hs := FractionValue.tabulate_spec m (fun i ↦ scalar (slack A b u i))
    (b - A *ᵥ u) (fun i ↦ cost (slack A b u i))
    (fun i ↦ by simp only [execution, slack_val])
  unfold transform
  rw [FractionValue.tabulate_spec m _ (fun i ↦ (A * B) i)
    (fun i ↦ ∑ j, cost (entry A B i j)) hr]
  simp only [Option.bind_eq_bind, Option.bind_some, hs]
  rfl

theorem transformed :
    ∃ t, transform A b B u = some ((A * B, b - A *ᵥ u), t) ∧
      Compared (ReducedAffineSystem.cost A b B u) t := by
  refine ⟨_, transform_exact A b B u, ?_⟩
  have hm := sum_cost fun i ↦ sum_cost fun j ↦ scalar_cost (entry A B i j)
  have hv := sum_cost fun i ↦ scalar_cost (slack A b u i)
  unfold Compared at *
  unfold ReducedAffineSystem.cost transformCost
  omega

end FlatnessBits.StackFrames
