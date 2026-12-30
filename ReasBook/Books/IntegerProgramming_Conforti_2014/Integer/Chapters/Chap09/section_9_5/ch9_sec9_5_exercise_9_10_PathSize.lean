/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_DecisionSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_TransformSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_LayerSize

/-! Exercise 9.10. Bound the data retained along a successful path in terms
of the original rational system. The fixed dimension determines the depth,
and the same polynomial works for all numbers of inequalities. -/
namespace FlatnessBits.Binary
open BranchSearch Polynomial

variable {m n : ℕ}

noncomputable def entryPoly (k : ℕ) (p : Polynomial ℕ) :=
  C (k + 1) * (decisionPoly k p + C k + C 2)

noncomputable def retainedPoly (n : ℕ) (p : Polynomial ℕ) :=
  let t := entryPoly (n + 1) p
  C (n + 1) * (C n * t + (layerPoly (n + 1) p + t))

noncomputable def childPoly (n : ℕ) (p : Polynomial ℕ) :=
  let r := X + retainedPoly n p
  C 4 * r^2 + C 8 * r

noncomputable def dataPoly (p : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => 0
  | n + 1 => decisionPoly (n + 1) p + (retainedPoly n p + (dataPoly p n).comp (childPoly n p))

theorem retained_length {s : FullStep} {p : Polynomial ℕ} (hs : OutputBound s p) (hf : FullSpec s)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    {d : Fin (n + 1) → ℤ} {l u : ℚ} (he : plan s A b = .split d l u)
    {j : ℤ} (hj : j ∈ Levels.levels l u) (hd : coefficientGcd d ∣ j) :
    let c := makeCut d l u
    RestoreSize.matrixSize c.D + EncodingSize.integerVector (c.origin j) ≤
      (retainedPoly n p).eval (rational_linear_system_encoding_size A b) := by
  intro c
  let L := rational_linear_system_encoding_size A b
  have hdir := decision_length hs A b hc
  rw [he,payload] at hdir
  have ht (i k : Fin (n + 1)) : EncodingSize.integer (c.T i k) ≤ (entryPoly (n + 1) p).eval L := by
    apply (NormalForm.transform_size d i k).trans
    simp only [NormalForm.transformBound, entryPoly, eval_mul, eval_add, eval_C]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hdir _) _)
  have hk := layer_length hs hf A b hc he hj
  apply (c.retained_size j ht hd).trans
  simp only [retainedPoly,eval_mul,eval_add,eval_C]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hk _) _)

theorem child_length (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (j : ℤ) {p : Polynomial ℕ}
    (h : RestoreSize.matrixSize c.D + EncodingSize.integerVector (c.origin j) ≤
      (retainedPoly n p).eval (rational_linear_system_encoding_size A b)) :
    rational_linear_system_encoding_size (c.childA A) (c.childb A b j) ≤
      (childPoly n p).eval (rational_linear_system_encoding_size A b) := by
  have hs : ReducedSize.inputSize A b c.D (c.origin j) ≤ rational_linear_system_encoding_size A b +
      (retainedPoly n p).eval (rational_linear_system_encoding_size A b) := by
    rw [ReducedSize.inputSize, Nat.add_assoc]
    exact Nat.add_le_add_left h _
  apply (ReducedSize.reduced_size A b c.D (c.origin j)).trans
  simp only [childPoly, eval_mul, eval_pow, eval_C, eval_add, eval_X]
  gcongr

theorem data_length {s : FullStep} {p : Polynomial ℕ} (hs : OutputBound s p) (hf : FullSpec s)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    {r : Witness n} (hr : search (plan s) A b = some r) :
    r.dataSize ≤ (dataPoly p n).eval (rational_linear_system_encoding_size A b) := by
  induction n generalizing b with
  | zero =>
    rw [search] at hr
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hr
    simp [Witness.seed,EncodingSize.integerVector,dataPoly]
  | succ n ih =>
    rw [search] at hr
    have hdir := decision_length hs A b hc
    cases he : plan s A b with
    | infeasible =>
      simp only [he] at hr
      contradiction
    | point z =>
      simp only [he,Option.some.injEq] at hr
      subst r
      rw [he,payload] at hdir
      rw [dataPoly,eval_add]
      exact hdir.trans (Nat.le_add_right _ _)
    | split d l u =>
      simp only [he] at hr
      obtain ⟨j,hj,hstep⟩ := List.exists_of_findSome?_eq_some hr
      let c := makeCut d l u
      change atLayer c A b (search (plan s)) j = some r at hstep
      rw [atLayer] at hstep
      split at hstep
      · rename_i hd
        obtain ⟨y,hy,hy'⟩ := Option.bind_eq_some_iff.mp hstep
        rw [liftBits_spec, Option.some.injEq] at hy'
        subst r
        have hret := retained_length hs hf A b hc he hj hd
        have hchild := child_length c A b j hret
        have hcompact := reduced_compact A b c.T (c.origin j) (NormalForm.transform_spec d).1 hc
        have hsize := ih (c.childA A) (c.childb A b j) hcompact hy
        rw [dataPoly,eval_add,eval_add,eval_comp]
        exact (Nat.add_le_add hret (hsize.trans (evalMono (dataPoly p n) hchild))).trans
          (Nat.le_add_left _ _)
      · contradiction

noncomputable def boxPoly (n : ℕ) : Polynomial ℕ :=
  X + C (2 * n) * (C (n * 3) + (C Explicit.coefficient * (C n + X + 1)^17 + C 3))

theorem box_length (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    rational_linear_system_encoding_size (BoxReduction.matrix A) (BoxReduction.boundedRhs A b) ≤
      (boxPoly n).eval (rational_linear_system_encoding_size A b) := by
  simpa only [boxPoly,eval_add,eval_mul,eval_pow,eval_C,eval_one,eval_X] using
    BoxReduction.augmented_size A b

theorem all_data_length {s : FullStep} {p : Polynomial ℕ} (hs : OutputBound s p) (hf : FullSpec s)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {r : Witness n}
    (hr : runAll (plan s) A b = some r) :
    r.dataSize ≤ ((dataPoly p n).comp (boxPoly n)).eval (rational_linear_system_encoding_size A b) := by
  rw [eval_comp]
  exact (data_length hs hf _ _ (BoxReduction.compact A b (BoxReduction.radius A b)) hr).trans
    (evalMono _ (box_length A b))

/-- For each fixed n, this polynomial bounds the executed addition and
doubling instructions in *all* successful lifts, in the original input size.
It does not charge construction of the search tree or the geometric phases. -/
theorem recovery_polynomial (s : Pipeline) (ts : Terms) (ht : ∀ x, fuel ts x = s.bound.eval x)
    (hp : ∀ n, PolytopeCorrect s n) (n : ℕ) :
    ∃ q : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
      (r : Witness n), runAll (plan (full s ts)) A b = some r →
        r.ticks ≤ q.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp'⟩ := full_length s ts ht hp
  refine ⟨(pathPolynomial n).comp ((dataPoly p n).comp (boxPoly n)),?_⟩
  intro l A b r h
  have hr := ((from_pipeline s ts ht hp A b).1 r h).2.2.2
  rw [eval_comp]
  exact hr.trans (evalMono _ (all_data_length hp' (full_spec s ts ht hp) A b h))

end FlatnessBits.Binary
