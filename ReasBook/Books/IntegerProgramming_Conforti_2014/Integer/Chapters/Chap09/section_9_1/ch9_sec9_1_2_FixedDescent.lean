/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MeasuredSelection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildArithmetic
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowTransform
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildTape

/-! A fixed row leads to no child or to exactly one smaller system.
The child reads the emitted word and recovers its own coefficients. -/
namespace FlatnessBits.FixedDescent
open LiftPath BranchSearch Polynomial
open Binary (childPoly retainedPoly child_length)
variable {m n : ℕ}

abbrev Runner (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Bits → Option (Answer n × ℕ)

def Within (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Option (Answer n × ℕ)) (budget : ℕ) : Prop :=
  ∃ a t, x = some (a, t) ∧ Valid A b a ∧ t + size a ≤ budget

def Correct (f : Runner m n) (p : Polynomial ℕ) : Prop :=
  ∀ (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    Within A b (f A b (system A b)) (p.eval (rational_linear_system_encoding_size A b))

def descend (child : Runner m n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (b : Fin m → ℚ) (i : Fin m) (xs : Bits) : Option (Answer (n + 1) × ℕ) := do
  let ((d, l, layer), t) ← MeasuredSelection.run n (A i) xs
  match layer with
  | none => return (none, t)
  | some j =>
    let ((c, z), e) ← RowTransform.translation d l j
    let ((M, r), w) ← ChildArithmetic.fromOrigin c A b z
    let (ys, u) ← EmitSystem.run ⟨m, n, M, r⟩
    let (a, v) ← ChildTape.call child ys
    return (push c.D z a, t + e + w + u + v)

noncomputable def emitBudget (n : ℕ) : Polynomial ℕ :=
  C 30 * (C 5 * childPoly n 0 + C (2*n.size + 2))

theorem emitted (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (j : ℤ) (h : rational_linear_system_encoding_size (c.childA A) (c.childb A b j) ≤
      (childPoly n 0).eval (rational_linear_system_encoding_size A b)) :
    ∃ t, ChildBits.encode c A b j = some (system (c.childA A) (c.childb A b j), t) ∧
      t ≤ (emitBudget n).eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨t, ht, hb⟩ := ChildBits.linear c A b j
  refine ⟨t, ht, hb.trans ?_⟩
  simp only [emitBudget, eval_mul, eval_C, eval_add]
  apply Nat.mul_le_mul_left
  refine (size_bounds _ _).2.trans ?_
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _

noncomputable def downstream (n : ℕ) (p : Polynomial ℕ) :=
  ChildArithmetic.budget.comp (X + retainedPoly n 0) + emitBudget n +
    ChildTape.budget.comp (emitBudget n) + retainedPoly n 0 + p.comp (childPoly n 0)

theorem one_child {child : Runner m n} {p : Polynomial ℕ} (ih : Correct child p)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (i : Fin m)
    {l : ℚ} {t : ℕ} {j : ℤ}
    (ht : MeasuredSelection.run n (A i) (system A b) =
      some ((FixedProjection.direction A i, l,
        FixedLayer.level (FixedProjection.direction A i) l), t))
    (hd : FixedProjection.direction A i ≠ 0)
    (he : Projection.extrema A b (FixedProjection.direction A i) = some (l, l))
    (hj : FixedLayer.level (FixedProjection.direction A i) l = some j)
    {e : ℕ} (hz : let c := makeCut (FixedProjection.direction A i) l l
      RowTransform.translation (FixedProjection.direction A i) l j = some ((c, c.origin j), e)) :
    Within A b (descend child A b i (system A b))
      (t + e + (downstream n p).eval (rational_linear_system_encoding_size A b)) := by
  let d := FixedProjection.direction A i
  let c := makeCut d l l
  have hr := FixedProjection.retained A b i he hj
  have hs := child_length c A b j (p := 0) hr
  obtain ⟨u, hu, hb⟩ := emitted c A b j hs
  obtain ⟨a, v, hv, ha, hw⟩ := ih (c.childA A) (c.childb A b j)
    (FixedLayer.child_compact A b d l j hc)
  obtain ⟨k, hk, bk⟩ := ChildTape.handoff _ _ child hv
  have hl := ChildTape.emitted (c.childA A) (c.childb A b j) hu
  have kr := bk.trans (evalMono ChildTape.budget (hl.le.trans hb))
  let w := ChildArithmetic.cost c A b j
  have hw' : w ≤ (ChildArithmetic.budget.comp (X + retainedPoly n 0)).eval
      (rational_linear_system_encoding_size A b) := by
    rw [eval_comp, eval_add, eval_X]
    apply (ChildArithmetic.bound c A b j).trans
    apply evalMono
    rw [ReducedSize.inputSize, Nat.add_assoc]
    exact Nat.add_le_add_left hr _
  refine ⟨push c.D (c.origin j) a, t + e + w + u + (k + v), ?_,
    FixedProjection.pushed A b i hd (Projection.encloses A b _ hc he) hj ha, ?_⟩
  · unfold ChildBits.encode at hu
    have hm := ChildArithmetic.execution c A b j
    unfold ChildArithmetic.run at hm
    dsimp only at hz
    unfold w c d at ⊢
    unfold c d at hu hk hm
    simp only [descend, ht, Option.bind_eq_bind, Option.bind_some, hj,
      hz, hm, hu, hk, Option.pure_def]
  · rw [downstream, eval_add, eval_add, eval_add, eval_add]
    simp only [eval_comp] at hw' ⊢
    have h₁ := (push_size c.D (c.origin j) a).trans (Nat.add_le_add_right hr _)
    have h₂ := hw.trans (evalMono p hs)
    omega

theorem bounded (n : ℕ) (p : Polynomial ℕ) : ∃ q : Polynomial ℕ, ∀ {m : ℕ}
    (child : Runner m n), Correct child p →
    ∀ (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ i, scan A b = some i →
    Within A b (descend child A b i (system A b))
      (q.eval (rational_linear_system_encoding_size A b)) := by
  obtain ⟨q, hq⟩ := MeasuredSelection.selected n
  obtain ⟨r, hr⟩ := RowTransform.selected n
  refine ⟨q + r + downstream n p, ?_⟩
  intro m child ih A b hc i hi
  obtain ⟨l, t, ht, hb, hd, he⟩ := hq A b i hi
  rw [eval_add, eval_add]
  cases hj : FixedLayer.level (FixedProjection.direction A i) l with
  | none =>
    refine ⟨none, t, ?_, FixedLayer.none_infeasible A b (Projection.encloses A b _ hc he) hj,
      hb.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩
    simp [descend, ht, hj]
  | some j =>
    obtain ⟨e, hz, be⟩ := hr A b i l j he hj
    obtain ⟨a, w, hw, ha, hu⟩ := one_child ih A b hc i ht hd he hj hz
    exact ⟨a, w, hw, ha, hu.trans (Nat.add_le_add_right (Nat.add_le_add hb be) _)⟩

end FlatnessBits.FixedDescent
