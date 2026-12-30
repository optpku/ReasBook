/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiftPath
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedLayer
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildBits

/-! The selected row supplies a singleton projection without a full-dimensional
solver. These bounds use only the source system. Denominator clearing and the
coordinate transformation are outside the projection instruction count. -/
namespace FlatnessBits.FixedProjection
open BranchSearch Binary Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
  (i : Fin m)

def direction := common_denominator_scaled_vector (A i)

def read (n : ℕ) (d : Fin (n + 1) → ℤ) (xs : Bits) : Option (ℚ × ℕ) := do
  let (some (l, _), t) ← DirectionExtrema.run n (frame (vector d) ++ xs) | none
  return (l, t)

theorem length :
    EncodingSize.integerVector (direction A i) ≤
      (decisionPoly (n + 1) 0).eval (rational_linear_system_encoding_size A b) := by
  have hi : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (A k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  simp only [decisionPoly, eval_add, eval_mul, eval_C, eval_X]
  apply (common_denominator_scaled_vector_encoding_size_le _).trans
  exact (Nat.mul_le_mul_left _ (hi.trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)

theorem selected (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (i : Fin m),
    scan A b = some i → ∃ l t,
      read n (direction A i) (system A b) = some (l, t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) ∧
      direction A i ≠ 0 ∧ Projection.extrema A b (direction A i) = some (l, l) := by
  obtain ⟨p, hp⟩ := DirectionExtrema.certified n
  refine ⟨p.comp (X + decisionPoly (n + 1) 0), ?_⟩
  intro m U v j h
  obtain ⟨hn, l, he⟩ := scan_spec U v h
  obtain ⟨t, ht, hb⟩ := hp U v (direction U j)
  refine ⟨l, t, ?_, ?_, hn, he⟩
  · change Projection.extrema U v (direction U j) = _ at he
    rw [he] at ht
    unfold DirectionBits.input at ht
    simp [read, ht]
  · rw [eval_comp, eval_add, eval_X]
    exact hb.trans (evalMono _ (Nat.add_le_add_left (length U v j) _))

theorem retained {l : ℚ} {j : ℤ}
    (he : Projection.extrema A b (direction A i) = some (l, l))
    (hj : FixedLayer.level (direction A i) l = some j) :
    let c := makeCut (direction A i) l l
    RestoreSize.matrixSize c.D + EncodingSize.integerVector (c.origin j) ≤
      (retainedPoly n 0).eval (rational_linear_system_encoding_size A b) := by
  intro c
  let L := rational_linear_system_encoding_size A b
  have hdir := length A b i
  have ht (u v : Fin (n + 1)) : EncodingSize.integer (c.T u v) ≤
      (entryPoly (n + 1) 0).eval L := by
    apply (NormalForm.transform_size (direction A i) u v).trans
    simp only [NormalForm.transformBound, entryPoly, eval_mul, eval_add, eval_C]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hdir _) _)
  obtain ⟨hm, hd⟩ := (FixedLayer.level_spec _ _).mp hj
  have hk : EncodingSize.integer j ≤ (layerPoly (n + 1) 0).eval L := by
    apply ((Levels.size hm).trans (Projection.extrema_size A b _ he)).trans
    simp only [Projection.bound, layerPoly, L, eval_add, eval_mul, eval_C, eval_X, eval_one]
    gcongr
  apply (c.retained_size j ht hd).trans
  simp only [retainedPoly, eval_mul, eval_add, eval_C]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hk _) _)

theorem pushed {l : ℚ} {j : ℤ} {r : LiftPath.Answer n}
    (hd : direction A i ≠ 0)
    (he : Levels.Encloses (rational_matrix_polyhedron A b) (direction A i) l l)
    (hj : FixedLayer.level (direction A i) l = some j) :
    let c := makeCut (direction A i) l l
    LiftPath.Valid (c.childA A) (c.childb A b j) r →
    LiftPath.Valid A b (LiftPath.push c.D (c.origin j) r) := by
  intro c h
  cases r with
  | none => exact fun hx ↦ h ((FixedLayer.feasible_iff A b hd he hj).mp hx)
  | some r =>
    refine ⟨h.1, ?_⟩
    rw [FixedLayer.points_eq A b hd he hj, h.2]
    unfold LiftPath.Residual.image
    rw [Set.image_image]
    rfl

end FlatnessBits.FixedProjection
